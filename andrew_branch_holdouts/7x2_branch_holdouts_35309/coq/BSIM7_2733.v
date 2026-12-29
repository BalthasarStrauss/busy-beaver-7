(* BSIM7_2733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23605509003 ops=21516544 p=12 *)
Lemma bsim_2733_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LG1LF_---1LB_1RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21516560). vm_cast_no_check (eq_refl (Some true)). Qed.
