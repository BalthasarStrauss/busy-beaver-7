(* BSIM7_6161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96439471946 ops=31053224 p=12 *)
Lemma bsim_6161_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LD0RD_0LE1LB_1LA0RF_1RE0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31053240). vm_cast_no_check (eq_refl (Some true)). Qed.
