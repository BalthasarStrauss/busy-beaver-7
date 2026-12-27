(* BSIM7_10746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208549665697939 ops=45054540 p=12 *)
Lemma bsim_10746_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LF0RF_1LB1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45054556). vm_cast_no_check (eq_refl (Some true)). Qed.
