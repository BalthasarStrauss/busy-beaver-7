(* BSIM7_3128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26165264088 ops=37604277 p=8 *)
Lemma bsim_3128_00 : halts (TM_from_str "1RB0RF_1LC0LA_1RA1RD_0RE1LD_0RG0LB_1RF0RC_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37604293). vm_cast_no_check (eq_refl (Some true)). Qed.
