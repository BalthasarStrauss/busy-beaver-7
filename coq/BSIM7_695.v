(* BSIM7_695.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561206 ops=31002133 p=12 *)
Lemma bsim_695_00 : halts (TM_from_str "1RB1LD_1LC---_0LD1LD_0LE1RF_0RF1LG_1RD1RE_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002149). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38310909069093 ops=31153190 p=12 *)
Lemma bsim_695_01 : halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LB0LF_0RA0RE_0LG---_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31153206). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16891017072624 ops=31284155 p=8 *)
Lemma bsim_695_02 : halts (TM_from_str "1RB1RG_1RC0LB_0LD0RD_1RE1LB_0RF1LD_1RA0RB_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31284171). vm_cast_no_check (eq_refl (Some true)). Qed.
