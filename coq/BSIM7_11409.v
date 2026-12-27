(* BSIM7_11409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9545204696362 ops=47262240 p=9 *)
Lemma bsim_11409_00 : halts (TM_from_str "1RB0RE_1RC1LE_1LD1RA_0LA1LD_0RG1RF_0RC1RA_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47262256). vm_cast_no_check (eq_refl (Some true)). Qed.
