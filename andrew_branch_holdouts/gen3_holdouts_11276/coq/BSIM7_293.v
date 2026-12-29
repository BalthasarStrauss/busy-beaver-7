(* BSIM7_293.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65457330636 ops=1228761 p=12 *)
Lemma bsim_293_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330635 ops=1228761 p=12 *)
Lemma bsim_293_01 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=65457330628 ops=1228761 p=12 *)
Lemma bsim_293_02 : ~ halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some false)). Qed.
