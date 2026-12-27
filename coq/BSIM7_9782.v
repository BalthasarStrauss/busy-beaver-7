(* BSIM7_9782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91663584524 ops=42865189 p=12 *)
Lemma bsim_9782_00 : halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LA1LE_1RF1RG_1RA1RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42865205). vm_cast_no_check (eq_refl (Some true)). Qed.
