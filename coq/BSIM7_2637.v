(* BSIM7_2637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209000060485335 ops=33640854 p=7 *)
Lemma bsim_2637_00 : halts (TM_from_str "1RB---_0RC1LF_1RD0RA_1RE1RD_0LB1RC_1RC1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33640870). vm_cast_no_check (eq_refl (Some true)). Qed.
