(* BSIM7_3548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081423046901 ops=31098899 p=12 *)
Lemma bsim_3548_00 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RB_1LF1LE_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31098915). vm_cast_no_check (eq_refl (Some true)). Qed.
