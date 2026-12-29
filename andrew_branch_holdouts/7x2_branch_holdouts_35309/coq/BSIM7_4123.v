(* BSIM7_4123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78095543346753 ops=44479313 p=12 *)
Lemma bsim_4123_00 : halts (TM_from_str "1RB1LD_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44479329). vm_cast_no_check (eq_refl (Some true)). Qed.
