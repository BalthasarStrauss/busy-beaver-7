(* BSIM7_6827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169608861709 ops=220018028 p=4 *)
Lemma bsim_6827_00 : halts (TM_from_str "1RB1LF_0RC0RB_1RD0RA_1LE---_1RC1LE_0LA0LG_1LD1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 220018044). vm_cast_no_check (eq_refl (Some true)). Qed.
