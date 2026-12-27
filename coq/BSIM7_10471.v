(* BSIM7_10471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78166681956 ops=44642356 p=6 *)
Lemma bsim_10471_00 : halts (TM_from_str "1RB---_0LC1RF_1LE1RD_1RC0RG_0RB0LE_0RD0RA_1RD1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44642372). vm_cast_no_check (eq_refl (Some true)). Qed.
