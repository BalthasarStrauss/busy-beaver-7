(* BSIM7_937.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36312519747058 ops=28805789 p=12 *)
Lemma bsim_937_00 : halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1RE1LD_0RF0RD_1LA0LA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28805805). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37761950739 ops=28933022 p=4 *)
Lemma bsim_937_01 : halts (TM_from_str "1RB0LF_0RC---_0RD1RG_1RE0LD_0LA1LE_1LD1RC_0RB0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 28933038). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46362231732817 ops=29006112 p=12 *)
Lemma bsim_937_02 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE1LG_0LA1LC_0LA1LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29006128). vm_cast_no_check (eq_refl (Some true)). Qed.
