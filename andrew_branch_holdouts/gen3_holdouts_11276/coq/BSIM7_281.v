(* BSIM7_281.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65457330643 ops=1228761 p=12 *)
Lemma bsim_281_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0LG_1RF0RA_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330643 ops=1228761 p=12 *)
Lemma bsim_281_01 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0RG_1RF0RA_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330641 ops=1228761 p=12 *)
Lemma bsim_281_02 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0RG_1RF0RA_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.
