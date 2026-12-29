(* BSIM7_2702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21001370435 ops=20912659 p=8 *)
Lemma bsim_2702_00 : halts (TM_from_str "1RB0RG_0RC0LE_0LD1RF_1RE---_1LB0LE_0RA0LA_1RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20912675). vm_cast_no_check (eq_refl (Some true)). Qed.
