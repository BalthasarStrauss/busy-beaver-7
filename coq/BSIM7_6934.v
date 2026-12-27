(* BSIM7_6934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64630448200364 ops=20629747 p=12 *)
Lemma bsim_6934_00 : halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1RE0LD_1LF0RF_1RB1LD_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20629763). vm_cast_no_check (eq_refl (Some true)). Qed.
