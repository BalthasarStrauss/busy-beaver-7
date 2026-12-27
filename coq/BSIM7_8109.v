(* BSIM7_8109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039951121071 ops=35728428 p=12 *)
Lemma bsim_8109_00 : halts (TM_from_str "1RB0LD_0RC1RE_0LD0RF_1LA1LD_1RB0RA_1RA1RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728444). vm_cast_no_check (eq_refl (Some true)). Qed.
