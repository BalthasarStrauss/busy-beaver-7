(* BSIM7_2208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20991382188 ops=10822734 p=12 *)
Lemma bsim_2208_00 : halts (TM_from_str "1RB0RG_1LC1RF_1LA0RD_1LD1LE_0LB0LA_0RB0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 10822750). vm_cast_no_check (eq_refl (Some true)). Qed.
