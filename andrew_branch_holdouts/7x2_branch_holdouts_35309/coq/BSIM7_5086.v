(* BSIM7_5086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10780061234 ops=71636916 p=12 *)
Lemma bsim_5086_00 : halts (TM_from_str "1RB---_1LC1LE_0RF0LD_0LE0LD_1RC1LG_1RE1RA_1RF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71636932). vm_cast_no_check (eq_refl (Some true)). Qed.
