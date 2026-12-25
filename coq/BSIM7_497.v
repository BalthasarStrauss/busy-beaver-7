(* BSIM7_497.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2814750673083725 ops=91856587 p=12 *)
Lemma bsim_497_00 : halts (TM_from_str "1RB0RC_1LA0RF_0LD1LC_1LE0LG_1RF---_1RG0RB_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91856603). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=195799096123 ops=97023435 p=12 *)
Lemma bsim_497_01 : halts (TM_from_str "1RB1LD_0LC1RE_1LA0LD_1LC0RB_0RF0RC_1RG0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 97023451). vm_cast_no_check (eq_refl (Some true)). Qed.
