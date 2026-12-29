(* BSIM7_2824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40113310522 ops=24534944 p=6 *)
Lemma bsim_2824_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24534960). vm_cast_no_check (eq_refl (Some true)). Qed.
