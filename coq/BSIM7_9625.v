(* BSIM7_9625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77306717680019 ops=25481809 p=9 *)
Lemma bsim_9625_00 : halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0LC_0RA1LD_0RG0RA_0RC0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25481825). vm_cast_no_check (eq_refl (Some true)). Qed.
