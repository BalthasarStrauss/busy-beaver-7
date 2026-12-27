(* BSIM7_2404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44145439176 ops=33194412 p=6 *)
Lemma bsim_2404_00 : halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_0RE1RB_1RD0RF_0RB---_1RB0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33194428). vm_cast_no_check (eq_refl (Some true)). Qed.
