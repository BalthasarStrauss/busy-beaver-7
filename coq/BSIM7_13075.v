(* BSIM7_13075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33694948404903 ops=34705760 p=12 *)
Lemma bsim_13075_00 : halts (TM_from_str "1RB1LG_0RC---_1RD1RF_1LE1LA_0LA0LD_0RA0RC_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34705776). vm_cast_no_check (eq_refl (Some true)). Qed.
