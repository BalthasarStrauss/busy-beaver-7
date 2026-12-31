(* BSIM7_18815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82448491700 ops=25024618 p=12 *)
Lemma bsim_18815_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD1RG_0LE1LA_1LA0LF_0RB0LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25024634). vm_cast_no_check (eq_refl (Some true)). Qed.
