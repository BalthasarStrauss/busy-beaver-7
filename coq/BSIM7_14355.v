(* BSIM7_14355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42218711595299 ops=24322697 p=12 *)
Lemma bsim_14355_00 : halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1RF0LC_1LD1LE_0RA1RD_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24322713). vm_cast_no_check (eq_refl (Some true)). Qed.
