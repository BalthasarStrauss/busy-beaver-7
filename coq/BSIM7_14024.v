(* BSIM7_14024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668950593 ops=23511192 p=12 *)
Lemma bsim_14024_00 : halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_1RE1LD_1LG1RF_0LG0LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23511208). vm_cast_no_check (eq_refl (Some true)). Qed.
