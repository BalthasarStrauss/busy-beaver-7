(* BSIM7_322.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114747168439 ops=1627062 p=12 *)
Lemma bsim_322_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114747168447 ops=1627062 p=12 *)
Lemma bsim_322_01 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114747168441 ops=1627062 p=12 *)
Lemma bsim_322_02 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.
