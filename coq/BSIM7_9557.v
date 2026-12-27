(* BSIM7_9557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=592636862803467 ops=42664125 p=10 *)
Lemma bsim_9557_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LE1LB_0RF1LE_0RA1RB_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664141). vm_cast_no_check (eq_refl (Some true)). Qed.
