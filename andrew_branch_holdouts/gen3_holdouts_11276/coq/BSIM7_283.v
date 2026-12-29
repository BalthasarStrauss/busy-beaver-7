(* BSIM7_283.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65457330641 ops=1228761 p=12 *)
Lemma bsim_283_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=65457330634 ops=1228761 p=12 *)
Lemma bsim_283_01 : ~ halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0RE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=65457330641 ops=1228761 p=12 *)
Lemma bsim_283_02 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.
