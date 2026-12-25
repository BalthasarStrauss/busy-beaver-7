(* BSIM7_349.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148221207782 ops=86370939 p=12 *)
Lemma bsim_349_00 : halts (TM_from_str "1RB1RD_1LC1RB_0LF1LA_0RB0RE_---0LF_1RD0LG_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86370955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=296200792851 ops=86407093 p=12 *)
Lemma bsim_349_01 : halts (TM_from_str "1RB1RG_0RC0RF_1LD0LA_0LE---_0LG1RF_1LC0RC_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86407109). vm_cast_no_check (eq_refl (Some true)). Qed.
