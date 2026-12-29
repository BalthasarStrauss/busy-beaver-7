(* BSIM7_13517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99310955387207 ops=24316483 p=12 *)
Lemma bsim_13517_00 : halts (TM_from_str "1RB1RC_1LA1RE_---1LD_1LA0LD_1LF0RG_1RB1RG_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24316499). vm_cast_no_check (eq_refl (Some true)). Qed.
