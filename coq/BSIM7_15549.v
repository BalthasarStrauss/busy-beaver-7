(* BSIM7_15549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37934142315467 ops=21415870 p=10 *)
Lemma bsim_15549_00 : halts (TM_from_str "1RB0RE_0RC1RD_1LA1RG_1RC---_1RB0LF_1LE0LG_0RE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
