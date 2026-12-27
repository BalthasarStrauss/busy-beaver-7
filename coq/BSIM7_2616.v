(* BSIM7_2616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49498036040752 ops=30134228 p=12 *)
Lemma bsim_2616_00 : halts (TM_from_str "1RB---_1LB0LC_1LD0RF_0LE1LF_1LA0LF_1RC0RG_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30134244). vm_cast_no_check (eq_refl (Some true)). Qed.
