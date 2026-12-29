(* BSIM7_253.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10184942102 ops=514064 p=12 *)
Lemma bsim_253_00 : halts (TM_from_str "1RB---_1RC0LA_1LD1RF_0LE1LD_1RF1LG_0RC0RF_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 514080). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13579745510 ops=514064 p=12 *)
Lemma bsim_253_01 : halts (TM_from_str "1RB---_1RC0LA_1LD1RF_0LE1LD_1RF1LG_0RC0RF_1RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 514080). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10185154842 ops=514064 p=12 *)
Lemma bsim_253_02 : halts (TM_from_str "1RB---_1RC0LA_1LD1RG_0LE0RE_1RG1LF_1LD1LB_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 514080). vm_cast_no_check (eq_refl (Some true)). Qed.
