(* BSIM7_2974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719532910606 ops=26297635 p=8 *)
Lemma bsim_2974_00 : halts (TM_from_str "1RB0RE_0RC0LE_1LD1RG_1LE0LD_1RC0LF_1RC---_0LG0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26297651). vm_cast_no_check (eq_refl (Some true)). Qed.
