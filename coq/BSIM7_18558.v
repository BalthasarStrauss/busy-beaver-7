(* BSIM7_18558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155263548132 ops=23543523 p=12 *)
Lemma bsim_18558_00 : halts (TM_from_str "1RB1RA_1LC1RF_1LE1LD_0RE0LC_---1LF_1LG0RB_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23543539). vm_cast_no_check (eq_refl (Some true)). Qed.
