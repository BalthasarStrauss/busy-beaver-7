(* BSIM7_6056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019798412 ops=88784030 p=9 *)
Lemma bsim_6056_00 : halts (TM_from_str "1RB0RC_1LA1RD_1LE0RB_1RC1RD_---0LF_1RE0LG_1RC1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784046). vm_cast_no_check (eq_refl (Some true)). Qed.
