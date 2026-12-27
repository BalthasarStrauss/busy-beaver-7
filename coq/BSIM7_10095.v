(* BSIM7_10095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2768618978635 ops=25212469 p=12 *)
Lemma bsim_10095_00 : halts (TM_from_str "1RB0LE_0RC0RB_1RD0RE_1LA0LF_0LD1RG_0RB0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25212485). vm_cast_no_check (eq_refl (Some true)). Qed.
