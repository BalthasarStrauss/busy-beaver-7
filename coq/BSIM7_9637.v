(* BSIM7_9637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79244338282784 ops=26527867 p=12 *)
Lemma bsim_9637_00 : halts (TM_from_str "1RB1RE_1RC1RB_0RD1LG_1RE1LA_1RF0LE_1LD0RC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26527883). vm_cast_no_check (eq_refl (Some true)). Qed.
