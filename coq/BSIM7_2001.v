(* BSIM7_2001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18750256580482 ops=28866302 p=12 *)
Lemma bsim_2001_00 : halts (TM_from_str "1RB0RC_0LA1RF_1RD0LE_1LE1RB_1LC1LE_1RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28866318). vm_cast_no_check (eq_refl (Some true)). Qed.
