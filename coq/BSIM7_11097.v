(* BSIM7_11097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61380225788248 ops=31436729 p=4 *)
Lemma bsim_11097_00 : halts (TM_from_str "1RB0LC_0LA---_0RD1RF_1RE0LF_1RA0RC_1LD1LG_1LE0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31436745). vm_cast_no_check (eq_refl (Some true)). Qed.
