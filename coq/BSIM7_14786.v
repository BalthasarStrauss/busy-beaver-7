(* BSIM7_14786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47089188950 ops=24249200 p=12 *)
Lemma bsim_14786_00 : halts (TM_from_str "1RB1RC_1LC0LF_1LD0RC_1RA0LE_---0LB_1RG1LF_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24249216). vm_cast_no_check (eq_refl (Some true)). Qed.
