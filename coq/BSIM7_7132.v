(* BSIM7_7132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14543471726326 ops=26018075 p=6 *)
Lemma bsim_7132_00 : halts (TM_from_str "1RB0LB_0RC1LA_1LD1RE_0LA0LF_0RD1RG_0RB---_0RC1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26018091). vm_cast_no_check (eq_refl (Some true)). Qed.
