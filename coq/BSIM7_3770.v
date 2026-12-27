(* BSIM7_3770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10799389634529 ops=20188939 p=12 *)
Lemma bsim_3770_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE0RE_1RG0LF_0LE1LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20188955). vm_cast_no_check (eq_refl (Some true)). Qed.
