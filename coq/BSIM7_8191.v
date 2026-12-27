(* BSIM7_8191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=130315453412 ops=38297990 p=6 *)
Lemma bsim_8191_00 : ~ halts (TM_from_str "1RB1RC_1LC1RA_0LF1RD_0RF1LE_0RC0LE_1LE0RG_1RA---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 38298006). vm_cast_no_check (eq_refl (Some false)). Qed.
