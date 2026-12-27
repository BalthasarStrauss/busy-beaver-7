(* BSIM7_3959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54240420291 ops=27247298 p=12 *)
Lemma bsim_3959_00 : halts (TM_from_str "1RB0RE_1LC1LG_1RD1LB_1LF0RA_0RG0LC_1LC0LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247314). vm_cast_no_check (eq_refl (Some true)). Qed.
