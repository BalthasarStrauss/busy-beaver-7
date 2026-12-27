(* BSIM7_9542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572008269705 ops=42645279 p=12 *)
Lemma bsim_9542_00 : halts (TM_from_str "1RB0LC_1RC1RA_1LD0RG_0RB0LE_1RD1LF_0LE0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645295). vm_cast_no_check (eq_refl (Some true)). Qed.
