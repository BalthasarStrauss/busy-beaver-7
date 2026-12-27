(* BSIM7_10833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79808223736 ops=45524300 p=12 *)
Lemma bsim_10833_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RD0RD_---1LB_1RF1LA_1RG1RD_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45524316). vm_cast_no_check (eq_refl (Some true)). Qed.
