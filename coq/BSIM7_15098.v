(* BSIM7_15098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195125865 ops=26166416 p=12 *)
Lemma bsim_15098_00 : halts (TM_from_str "1RB1LA_1RC1RD_1LA0RF_1RB0LE_0RB1LF_0RG1RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
