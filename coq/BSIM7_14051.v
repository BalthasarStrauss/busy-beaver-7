(* BSIM7_14051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13594287215913 ops=21095577 p=9 *)
Lemma bsim_14051_00 : halts (TM_from_str "1RB0LD_1LC1LA_0RD1RD_1LE0RC_0RC1LF_1LG---_0LA1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21095593). vm_cast_no_check (eq_refl (Some true)). Qed.
