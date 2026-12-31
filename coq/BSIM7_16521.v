(* BSIM7_16521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15919792685552 ops=22135641 p=9 *)
Lemma bsim_16521_00 : halts (TM_from_str "1RB1RE_1RC0LC_1LD1RG_0RE0LD_0LF---_1LB0RE_0RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
