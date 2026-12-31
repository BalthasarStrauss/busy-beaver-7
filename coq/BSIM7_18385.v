(* BSIM7_18385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30407462792 ops=23042578 p=12 *)
Lemma bsim_18385_00 : halts (TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA0LD_1RC0RF_1LF0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042594). vm_cast_no_check (eq_refl (Some true)). Qed.
