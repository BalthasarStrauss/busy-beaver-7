(* BSIM7_5291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35115659342276 ops=33065193 p=12 *)
Lemma bsim_5291_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0LB_0LE1LD_1LA1RE_1LG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
