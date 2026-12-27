(* BSIM7_5562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28461936974832 ops=24646739 p=12 *)
Lemma bsim_5562_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RB_1LA0LE_0RG1LF_0LG---_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24646755). vm_cast_no_check (eq_refl (Some true)). Qed.
