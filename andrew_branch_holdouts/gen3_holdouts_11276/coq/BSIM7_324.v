(* BSIM7_324.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114747168439 ops=1627062 p=12 *)
Lemma bsim_324_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114747168435 ops=1627062 p=12 *)
Lemma bsim_324_01 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=114747168456 ops=1627064 p=12 *)
Lemma bsim_324_02 : ~ halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1627080). vm_cast_no_check (eq_refl (Some false)). Qed.
