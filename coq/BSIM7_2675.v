(* BSIM7_2675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56126654259145 ops=21338680 p=8 *)
Lemma bsim_2675_00 : halts (TM_from_str "1RB0LD_1RC1LE_1LD0RG_1LA0LA_0RC1RF_1LA0RA_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21338696). vm_cast_no_check (eq_refl (Some true)). Qed.
