(* BSIM7_7010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703362888320 ops=30943966 p=12 *)
Lemma bsim_7010_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_0LE---_1LG0RF_1RE0LC_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943982). vm_cast_no_check (eq_refl (Some true)). Qed.
