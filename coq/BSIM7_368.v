(* BSIM7_368.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218554892250549 ops=57785361 p=5 *)
Lemma bsim_368_00 : halts (TM_from_str "1RB---_1LC0LB_1RD0LC_1LE0RG_0RD1LF_1LA1RB_1RC0RD") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 57785377). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=445661005479726 ops=60178472 p=12 *)
Lemma bsim_368_01 : halts (TM_from_str "1RB---_1RC1LF_1RD0RB_0RE1RA_1LA0RE_1LG0LF_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60178488). vm_cast_no_check (eq_refl (Some true)). Qed.
