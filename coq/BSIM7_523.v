(* BSIM7_523.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72234258093 ops=26166416 p=12 *)
Lemma bsim_523_00 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RE1LD_---1RA_0RB1LG_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72240714363 ops=26166416 p=12 *)
Lemma bsim_523_01 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RE1LD_---1RA_0RG1LA_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90292816890 ops=26166416 p=12 *)
Lemma bsim_523_02 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RD_1RE1LD_0LG1RA_0RB0RE_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
