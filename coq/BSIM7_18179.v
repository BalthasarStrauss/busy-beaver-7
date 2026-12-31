(* BSIM7_18179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23653561795 ops=20875436 p=10 *)
Lemma bsim_18179_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0LC1LC_1RA0LG_0RC1RC_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20875452). vm_cast_no_check (eq_refl (Some true)). Qed.
