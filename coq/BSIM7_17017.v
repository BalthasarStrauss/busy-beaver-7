(* BSIM7_17017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83871825133070 ops=23518790 p=12 *)
Lemma bsim_17017_00 : halts (TM_from_str "1RB0RB_0RC1RA_0RD1RA_1RE1RF_1LD0LB_---1LG_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23518806). vm_cast_no_check (eq_refl (Some true)). Qed.
