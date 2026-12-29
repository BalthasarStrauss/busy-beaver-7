(* BSIM7_13180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42687177905481 ops=29318821 p=12 *)
Lemma bsim_13180_00 : halts (TM_from_str "1RB1RF_1LC0LA_---1LD_0LE0RB_1LA1LG_1RA0LE_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29318837). vm_cast_no_check (eq_refl (Some true)). Qed.
