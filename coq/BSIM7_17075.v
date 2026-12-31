(* BSIM7_17075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62550069391511 ops=22730467 p=10 *)
Lemma bsim_17075_00 : halts (TM_from_str "1RB---_1LC1LE_1RF0RD_1RC0LE_1LD0LB_1LE0RG_0RA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730483). vm_cast_no_check (eq_refl (Some true)). Qed.
