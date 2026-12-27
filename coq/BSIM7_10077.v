(* BSIM7_10077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22719990242752 ops=22300193 p=8 *)
Lemma bsim_10077_00 : halts (TM_from_str "1RB0LF_1RC1RG_0RD0RC_1RE0LD_1LA1RA_0LE0LF_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22300209). vm_cast_no_check (eq_refl (Some true)). Qed.
