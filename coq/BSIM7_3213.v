(* BSIM7_3213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149697188883 ops=25048937 p=12 *)
Lemma bsim_3213_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LD---_1LA0LG_1LD1RF_0RE1LA_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25048953). vm_cast_no_check (eq_refl (Some true)). Qed.
