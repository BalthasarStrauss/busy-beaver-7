(* BSIM7_10271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7447539975341 ops=43890277 p=12 *)
Lemma bsim_10271_00 : halts (TM_from_str "1RB0RE_1LC0RE_0LE0RD_0LB1LD_1RF0LG_1RB0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
