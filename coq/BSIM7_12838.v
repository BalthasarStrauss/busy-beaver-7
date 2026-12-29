(* BSIM7_12838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92029940490876 ops=28953317 p=12 *)
Lemma bsim_12838_00 : halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_1RA0LF_1LG0LE_0LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28953333). vm_cast_no_check (eq_refl (Some true)). Qed.
