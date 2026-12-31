(* BSIM7_18125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28450619093033 ops=21415870 p=10 *)
Lemma bsim_18125_00 : halts (TM_from_str "1RB0LE_0RC1RF_0LD1RG_0RE1LA_1LA0LG_1RC---_0RA1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
