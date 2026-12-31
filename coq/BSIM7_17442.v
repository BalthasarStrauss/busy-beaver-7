(* BSIM7_17442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648571466271 ops=24460637 p=12 *)
Lemma bsim_17442_00 : halts (TM_from_str "1RB1RE_1LC1LE_0LF1LD_0RA---_1LC0RE_1RG0LB_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24460653). vm_cast_no_check (eq_refl (Some true)). Qed.
