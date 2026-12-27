(* BSIM7_6629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75301612509 ops=37146701 p=12 *)
Lemma bsim_6629_00 : halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA1LF_0LD1RE_1LD0RG_0LD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37146717). vm_cast_no_check (eq_refl (Some true)). Qed.
