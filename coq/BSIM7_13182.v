(* BSIM7_13182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528688486397 ops=29471573 p=12 *)
Lemma bsim_13182_00 : halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1LE0RG_0RF0LE_0LG0LA_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
