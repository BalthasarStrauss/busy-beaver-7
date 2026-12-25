(* BSIM7_269.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571940662502 ops=43740792 p=12 *)
Lemma bsim_269_00 : halts (TM_from_str "1RB0RB_1LC1RF_1LE1LD_1LC0RG_1RA0LD_0RB0RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=218433033566438 ops=71955229 p=12 *)
Lemma bsim_269_01 : halts (TM_from_str "1RB---_1RC0RG_0RD0RF_1RE0LB_1LF1RC_0LG0LF_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71955245). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=259730097139091 ops=73799550 p=12 *)
Lemma bsim_269_02 : halts (TM_from_str "1RB1LF_1LC1RF_1LA1LD_1LE0RD_0LC0LF_1RG0LA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73799566). vm_cast_no_check (eq_refl (Some true)). Qed.
