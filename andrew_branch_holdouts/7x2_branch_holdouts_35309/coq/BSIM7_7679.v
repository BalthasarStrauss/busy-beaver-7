(* BSIM7_7679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11692798477378123 ops=464766696 p=12 *)
Lemma bsim_7679_00 : halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RE1RB_1RF0RG_0RA0RE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766712). vm_cast_no_check (eq_refl (Some true)). Qed.
