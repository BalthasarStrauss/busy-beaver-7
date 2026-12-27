(* BSIM7_9534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198293 ops=42645273 p=12 *)
Lemma bsim_9534_00 : halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LC0LD_1RF---_1RG0RB_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645289). vm_cast_no_check (eq_refl (Some true)). Qed.
