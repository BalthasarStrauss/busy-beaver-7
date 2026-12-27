(* BSIM7_4224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72390809511480 ops=28788496 p=10 *)
Lemma bsim_4224_00 : halts (TM_from_str "1RB0LG_0RC0RB_0LD1RB_1LE---_0LF1LD_1LA0RE_0LF1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28788512). vm_cast_no_check (eq_refl (Some true)). Qed.
