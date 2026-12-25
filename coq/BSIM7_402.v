(* BSIM7_402.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237299443028042 ops=61447672 p=12 *)
Lemma bsim_402_00 : halts (TM_from_str "1RB1LC_0LA1RF_1RD1LD_1LG0LE_---1LF_1LA0RF_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61447688). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=220797938067 ops=83461038 p=12 *)
Lemma bsim_402_01 : halts (TM_from_str "1RB1LA_1LA0RC_1LD1RD_1LE1RD_---1LF_1LG0RG_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83461054). vm_cast_no_check (eq_refl (Some true)). Qed.
