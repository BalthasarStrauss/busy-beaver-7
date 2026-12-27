(* BSIM7_10311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86032977572120 ops=44006436 p=12 *)
Lemma bsim_10311_00 : halts (TM_from_str "1RB0LF_1RC0RC_0RD0RA_1LE1RG_0LA1LC_1LA0LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44006452). vm_cast_no_check (eq_refl (Some true)). Qed.
