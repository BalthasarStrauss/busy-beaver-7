(* BSIM7_295.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26099706307608 ops=20251366 p=12 *)
Lemma bsim_295_00 : halts (TM_from_str "1RB---_0RC1RA_0RD0RF_1LE0LD_1RF0LD_1RG0RE_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20251382). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49178264049 ops=20560827 p=12 *)
Lemma bsim_295_01 : halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LB1RE_1RF0RA_1LC0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20560843). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30012352699046 ops=20926150 p=12 *)
Lemma bsim_295_02 : halts (TM_from_str "1RB0RF_0RC0RB_1LD1LA_1LE0LG_1LF0LC_1RE1LD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926166). vm_cast_no_check (eq_refl (Some true)). Qed.
