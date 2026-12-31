(* BSIM7_18428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16535399331317 ops=22092735 p=12 *)
Lemma bsim_18428_00 : halts (TM_from_str "1RB1RC_1RC1RB_1LD0RC_0LA1LE_0LD0LF_1RA1LG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22092751). vm_cast_no_check (eq_refl (Some true)). Qed.
