(* BSIM7_175.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20018228322618 ops=20717335 p=12 *)
Lemma bsim_175_00 : halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LC1LD_---0RF_0LB0RG_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717351). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83881539122446 ops=23548466 p=9 *)
Lemma bsim_175_01 : halts (TM_from_str "1RB0RF_0RC0RA_1LD0RE_0LE0LG_1LF0LC_1RB0LD_1LF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=53352775063120 ops=46219117 p=12 *)
Lemma bsim_175_02 : halts (TM_from_str "1RB0RE_0LC0RA_0RF1RD_0RE1RA_1RC0LG_0LG---_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46219133). vm_cast_no_check (eq_refl (Some true)). Qed.
