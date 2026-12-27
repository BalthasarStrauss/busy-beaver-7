(* BSIM7_5366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4414600795882 ops=22185729 p=12 *)
Lemma bsim_5366_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LC1LD_0RA1RB_0RG0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22185745). vm_cast_no_check (eq_refl (Some true)). Qed.
