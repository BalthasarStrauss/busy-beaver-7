(* BSIM7_3267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737544280024 ops=33820663 p=12 *)
Lemma bsim_3267_00 : halts (TM_from_str "1RB0RE_0RC1RG_1RD---_1LE0LF_1RA0LD_1LD1LD_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33820679). vm_cast_no_check (eq_refl (Some true)). Qed.
