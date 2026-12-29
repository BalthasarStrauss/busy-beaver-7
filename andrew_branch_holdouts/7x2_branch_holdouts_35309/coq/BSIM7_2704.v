(* BSIM7_2704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21016262781 ops=20912659 p=8 *)
Lemma bsim_2704_00 : halts (TM_from_str "1RB0RG_0RC0LE_1LD1RF_0LB---_1LB1RD_0RA0LA_1RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20912675). vm_cast_no_check (eq_refl (Some true)). Qed.
