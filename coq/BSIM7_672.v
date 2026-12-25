(* BSIM7_672.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46522826301748 ops=20816241 p=9 *)
Lemma bsim_672_00 : halts (TM_from_str "1RB1RA_1LC0RF_---1LD_1LE0LD_1LA1RB_0LB0RG_0RA1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20816257). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42597553010 ops=20964823 p=12 *)
Lemma bsim_672_01 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RG0RE_1LF1RF_1RD0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40444559043343 ops=21037957 p=12 *)
Lemma bsim_672_02 : halts (TM_from_str "1RB1RG_1LB1RC_0RF1LD_1RE0LD_0RB---_1RA1RC_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21037973). vm_cast_no_check (eq_refl (Some true)). Qed.
