(* BSIM7_11062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18241204364733 ops=26266271 p=12 *)
Lemma bsim_11062_00 : halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LE0LD_1RF1LD_1RG---_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26266287). vm_cast_no_check (eq_refl (Some true)). Qed.
