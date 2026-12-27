(* BSIM7_2222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65653234171 ops=31304361 p=12 *)
Lemma bsim_2222_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD1LA_1LG1RC_1RF1LB_0RC0RE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304377). vm_cast_no_check (eq_refl (Some true)). Qed.
