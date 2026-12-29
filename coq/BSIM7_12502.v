(* BSIM7_12502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773927937303 ops=29471582 p=12 *)
Lemma bsim_12502_00 : halts (TM_from_str "1RB0LC_1LA0RG_0RC1LD_1LE---_0LF0LD_1LA0RC_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471598). vm_cast_no_check (eq_refl (Some true)). Qed.
