(* BSIM7_758.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51520237259996 ops=37395224 p=12 *)
Lemma bsim_758_00 : halts (TM_from_str "1RB0RE_0RC1RD_1RD---_1RE0LF_1LD1RG_1LD1LF_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37395240). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=438489740591774 ops=37409451 p=12 *)
Lemma bsim_758_01 : halts (TM_from_str "1RB0RG_1LC1RE_0LA0LD_1LA0LG_1RF0LD_---1LG_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37409467). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80418762398661 ops=37427754 p=12 *)
Lemma bsim_758_02 : halts (TM_from_str "1RB0LF_1LC1RD_1LG1LA_0RA0LE_---0LC_0LE1RF_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37427770). vm_cast_no_check (eq_refl (Some true)). Qed.
