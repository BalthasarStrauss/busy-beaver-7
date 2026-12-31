(* BSIM7_16765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37422301843804 ops=22983870 p=10 *)
Lemma bsim_16765_00 : halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0RA_0RF1RF_0RB1RG_---1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22983886). vm_cast_no_check (eq_refl (Some true)). Qed.
