#[cfg(not(target_arch = "wasm32"))]
pub struct Timer(std::time::Instant);

#[cfg(not(target_arch = "wasm32"))]
impl Timer {
    #[inline(always)]
    pub fn now() -> Self {
        Self(std::time::Instant::now())
    }
    #[inline(always)]
    pub fn elapsed_us(&self) -> f64 {
        self.0.elapsed().as_secs_f64() * 1e6
    }
    #[inline(always)]
    pub fn elapsed_ms(&self) -> f64 {
        self.0.elapsed().as_secs_f64() * 1e3
    }
}

#[cfg(target_arch = "wasm32")]
pub struct Timer;

#[cfg(target_arch = "wasm32")]
impl Timer {
    #[inline(always)]
    pub fn now() -> Self {
        Self
    }
    #[inline(always)]
    pub fn elapsed_us(&self) -> f64 {
        0.0
    }
    #[inline(always)]
    pub fn elapsed_ms(&self) -> f64 {
        0.0
    }
}
