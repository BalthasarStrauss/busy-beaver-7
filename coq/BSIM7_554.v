(* BSIM7_554.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201549181596 ops=36559616 p=12 *)
Lemma bsim_554_00 : halts (TM_from_str "1RB1LE_0RC1RF_1LD0RE_1RA1LD_1RB0LA_1RG---_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36559632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66143459029 ops=36724134 p=12 *)
Lemma bsim_554_01 : halts (TM_from_str "1RB1RF_0RC0RD_0LD1RG_1LD0LE_1RA1LE_0LE0RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36724150). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=349464995412 ops=37178803 p=8 *)
Lemma bsim_554_02 : halts (TM_from_str "1RB1RF_1LC0RD_0LG1LD_1RE1LD_---1RA_1LB0LG_1LD1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37178819). vm_cast_no_check (eq_refl (Some true)). Qed.
