(* BSIM7_1330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=441178945230 ops=2392257 p=12 *)
Lemma bsim_1330_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1RF0LC_1RE1LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392273). vm_cast_no_check (eq_refl (Some true)). Qed.
