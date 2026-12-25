(* BSIM7_618.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209004189121 ops=65341257 p=10 *)
Lemma bsim_618_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LC0LD_1LE1LD_1RF1LA_---0RE_0LB1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 65341273). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=159108197222 ops=65430664 p=12 *)
Lemma bsim_618_01 : halts (TM_from_str "1RB0LB_1RC1RG_0RD0RB_1LE1RD_1LF0LA_---0LD_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65430680). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=173991652112 ops=66060229 p=12 *)
Lemma bsim_618_02 : halts (TM_from_str "1RB1RE_1LC0RG_0LF1LD_1RE0LC_1LB1RD_0RD0RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66060245). vm_cast_no_check (eq_refl (Some true)). Qed.
