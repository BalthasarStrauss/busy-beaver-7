(* BSIM7_15728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24645699880 ops=27243951 p=8 *)
Lemma bsim_15728_00 : halts (TM_from_str "1RB1RE_1RC0RD_1LD1RE_1LE0LD_0RA1RF_0RB1RG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27243967). vm_cast_no_check (eq_refl (Some true)). Qed.
