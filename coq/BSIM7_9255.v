(* BSIM7_9255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67590277043765 ops=41523926 p=12 *)
Lemma bsim_9255_00 : halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1RA1LG_1RF0LF_0RF0RA_0LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41523942). vm_cast_no_check (eq_refl (Some true)). Qed.
