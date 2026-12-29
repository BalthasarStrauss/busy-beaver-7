(* BSIM7_2213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4905346741978 ops=11000697 p=12 *)
Lemma bsim_2213_00 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RE_1RE1RG_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11000713). vm_cast_no_check (eq_refl (Some true)). Qed.
