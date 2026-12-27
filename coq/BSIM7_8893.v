(* BSIM7_8893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51852398614442 ops=40958529 p=8 *)
Lemma bsim_8893_00 : halts (TM_from_str "1RB1LF_1RC1RB_1RD0RB_1LE0LF_0LA0RF_1LG1LD_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40958545). vm_cast_no_check (eq_refl (Some true)). Qed.
