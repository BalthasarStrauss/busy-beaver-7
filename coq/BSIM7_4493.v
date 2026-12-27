(* BSIM7_4493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110921393127869 ops=34173914 p=12 *)
Lemma bsim_4493_00 : halts (TM_from_str "1RB0RF_1RC0RB_1LD1RB_0LA0LE_1LF1RC_0RG1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34173930). vm_cast_no_check (eq_refl (Some true)). Qed.
