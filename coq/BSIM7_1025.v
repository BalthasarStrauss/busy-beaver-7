(* BSIM7_1025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=762824610968026 ops=38267413 p=12 *)
Lemma bsim_1025_00 : halts (TM_from_str "1RB0LB_1LC---_0RC0LD_1LE0RG_1LF1LD_1RG0LA_1RG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38267429). vm_cast_no_check (eq_refl (Some true)). Qed.
