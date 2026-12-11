/// Cryptographic protocols built purely on the Kummer surface K_{E,T} (zero Jacobian lifts):
///   1. X-Humbert254: 32-byte Diffie-Hellman key exchange with constant-time 2D GLV.
///   2. qDSA-Humbert254: 64-byte compact digital signatures (Renes-Smith Asiacrypt 2017) with 2D GLV.
///   3. EC-Dickson PRF: Elliptic/Kummer power-residue pseudorandom function backed by our sharp
///      autocorrelation bounds (2k*sqrt(p) + 2k for n=2, Weil-Deligne + multiplicative character bounds).
use crate::fp127::Fp127;
use crate::kummer::{proj_eq, KummerCurve};
use crate::scalar::{Sha256, U256};

/// 32-byte compressed public key / Kummer point.
pub type PublicKey = [u8; 32];
/// 32-byte shared secret.
pub type SharedSecret = [u8; 32];
/// 64-byte qDSA signature: (compressed R [32B], scalar s [32B]).
pub type Signature = [u8; 64];

/// Secret keypair containing scalar `d in [1, q-1]`, deterministic nonce seed, and cached public key.
#[derive(Clone, Debug)]
pub struct Keypair {
    pub secret: U256,
    pub nonce_seed: [u8; 32],
    pub public: PublicKey,
}

fn hash_to_scalar(domain: &[u8], parts: &[&[u8]], q: U256) -> U256 {
    let mut h = Sha256::new();
    h.update(domain);
    for p in parts {
        h.update(p);
    }
    let digest = h.finalize();
    U256::from_le_bytes(digest).rem_mod(q)
}

impl<const C: u64> KummerCurve<C> {
    /// Generate a deterministic keypair from a 32-byte master seed.
    pub fn keygen(&self, seed: [u8; 32], nbits_half: usize) -> Keypair {
        let mut d = hash_to_scalar(b"Humbert254-keygen-sk", &[&seed], self.glv.q);
        if d == U256::ZERO {
            d = U256::ONE;
        }
        let mut h_nonce = Sha256::new();
        h_nonce.update(b"Humbert254-keygen-nonce");
        h_nonce.update(&seed);
        let nonce_seed = h_nonce.finalize();

        let pk_pt = self.scalarmul_base_glv_ct(d, nbits_half);
        let public = self.compress(pk_pt);
        Keypair {
            secret: d,
            nonce_seed,
            public,
        }
    }

    /// X-Humbert254 Diffie-Hellman: compute 32-byte shared secret from local secret scalar and peer public key.
    /// Rejects off-curve points and the identity element O.
    pub fn diffie_hellman(
        &self,
        secret: U256,
        peer_public: PublicKey,
        nbits_half: usize,
    ) -> Option<SharedSecret> {
        let peer_pt = self.decompress(peer_public, Fp127::sqrt)?;
        if proj_eq(peer_pt, self.o_can) {
            return None;
        }
        let shared_pt = self.scalarmul_glv_ct(peer_pt, secret, nbits_half);
        if proj_eq(shared_pt, self.o_can) {
            return None;
        }
        let raw = self.compress(shared_pt);
        let mut h = Sha256::new();
        h.update(b"X-Humbert254-DH-v1");
        h.update(&raw);
        Some(h.finalize())
    }

    /// qDSA-Humbert254 Sign (Renes-Smith Asiacrypt 2017) purely on K_can with constant-time 2D GLV.
    pub fn qdsa_sign(&self, kp: &Keypair, msg: &[u8], nbits_half: usize) -> Signature {
        let q = self.glv.q;
        let mut r = hash_to_scalar(b"qDSA-Humbert254-nonce", &[&kp.nonce_seed, msg], q);
        if r == U256::ZERO {
            r = U256::ONE;
        }
        let r_pt = self.scalarmul_base_glv_ct(r, nbits_half);
        let r_bytes = self.compress(r_pt);

        let h = hash_to_scalar(
            b"qDSA-Humbert254-chal",
            &[&r_bytes, &kp.public, msg],
            q,
        );
        let hd = h.mul_mod(kp.secret, q);
        let s = r.sub_mod(hd, q);

        let mut sig = [0u8; 64];
        sig[0..32].copy_from_slice(&r_bytes);
        sig[32..64].copy_from_slice(&s.to_le_bytes());
        sig
    }

    /// qDSA-Humbert254 Verify purely on K_can (ZERO Jacobian lifts, ZERO y-recovery!).
    /// Checks R in { [s]G + [h]Q, [s]G - [h]Q } via exact canonical biquadratic forms B_ij.
    pub fn qdsa_verify(
        &self,
        public: PublicKey,
        msg: &[u8],
        sig: Signature,
        nbits_half: usize,
    ) -> bool {
        let q = self.glv.q;
        let mut r_bytes = [0u8; 32];
        let mut s_bytes = [0u8; 32];
        r_bytes.copy_from_slice(&sig[0..32]);
        s_bytes.copy_from_slice(&sig[32..64]);

        let s = U256::from_le_bytes(s_bytes);
        if s >= q {
            return false;
        }
        let q_pt = match self.decompress(public, Fp127::sqrt) {
            Some(pt) if !proj_eq(pt, self.o_can) => pt,
            _ => return false,
        };
        let r_pt = match self.decompress(r_bytes, Fp127::sqrt) {
            Some(pt) => pt,
            None => return false,
        };

        let h = hash_to_scalar(b"qDSA-Humbert254-chal", &[&r_bytes, &public, msg], q);

        if s == U256::ZERO {
            let p2 = self.scalarmul_glv_ct(q_pt, h, nbits_half);
            return proj_eq(p2, r_pt);
        }
        if h == U256::ZERO {
            let p1 = self.scalarmul_base_glv_ct(s, nbits_half);
            return proj_eq(p1, r_pt);
        }

        let p1 = self.scalarmul_base_glv_ct(s, nbits_half);
        let p2 = self.scalarmul_glv_ct(q_pt, h, nbits_half);
        self.verify_sum_or_diff(p1, p2, r_pt)
    }

    /// EC-Dickson / Kummer Legendre-type PRF bit: evaluates the quadratic residue character
    /// of the canonical Kummer coordinate ratio `x1 / x0` at `[key + input]G`.
    /// Security rests on prime-field DLP + Weil-Deligne / 2nd-moment & multiplicative-character
    /// pseudorandomness bounds established in our companion cryptanalytic barrier study.
    pub fn kummer_legendre_prf_bit(&self, key: U256, input: U256, nbits_half: usize) -> u8 {
        let idx = key.add_mod(input, self.glv.q);
        let pt = self.scalarmul_base_glv_ct(idx, nbits_half);
        // chi(pt[1] * pt[0]) == chi(pt[1] / pt[0]) (projectively invariant under scaling by lambda^2!)
        let prod = pt[0].mul(pt[1]);
        if prod.legendre() == 1 { 1 } else { 0 }
    }
}
