(* BSIM7_8132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122636125751 ops=36238690 p=12 *)
Lemma bsim_8132_00 : halts (TM_from_str "1RB1RA_1LC1RD_1RA1LB_1LF0LE_---0RA_1LG1LF_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36238706). vm_cast_no_check (eq_refl (Some true)). Qed.
