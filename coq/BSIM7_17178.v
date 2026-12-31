(* BSIM7_17178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000802646551 ops=23926451 p=12 *)
Lemma bsim_17178_00 : halts (TM_from_str "1RB---_0RC0RA_0LD0LG_1RE0LE_1RF0LE_1LG0RB_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926467). vm_cast_no_check (eq_refl (Some true)). Qed.
