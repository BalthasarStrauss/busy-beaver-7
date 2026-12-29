(* BSIM7_4125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78095589922696 ops=44479314 p=12 *)
Lemma bsim_4125_00 : halts (TM_from_str "1RB---_1LC1RA_1RE1LD_0LC0LD_0RF0LF_1LD1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44479330). vm_cast_no_check (eq_refl (Some true)). Qed.
