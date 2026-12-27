(* BSIM7_2615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104423237064 ops=30056818 p=12 *)
Lemma bsim_2615_00 : halts (TM_from_str "1RB0RF_0RC1LE_0LD0LA_1LB---_1RA1LG_0RC1RA_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30056834). vm_cast_no_check (eq_refl (Some true)). Qed.
