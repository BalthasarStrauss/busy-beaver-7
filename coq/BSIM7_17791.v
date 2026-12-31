(* BSIM7_17791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19864116502094 ops=20635628 p=7 *)
Lemma bsim_17791_00 : halts (TM_from_str "1RB1RD_1RC1LF_1RD1RG_0RE1RA_1LF0RD_0LB0LF_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20635644). vm_cast_no_check (eq_refl (Some true)). Qed.
