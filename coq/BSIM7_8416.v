(* BSIM7_8416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19238955891 ops=39654967 p=4 *)
Lemma bsim_8416_00 : halts (TM_from_str "1RB1RF_0RC---_1RD0RA_0RE0LG_1RF1RB_0LD0RA_1LF1LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 39654983). vm_cast_no_check (eq_refl (Some true)). Qed.
