(* BSIM7_14054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52119610372 ops=21513620 p=12 *)
Lemma bsim_14054_00 : halts (TM_from_str "1RB0LB_1LC1LA_1RG1LD_0LE0LF_1RF1LD_1RB0RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21513636). vm_cast_no_check (eq_refl (Some true)). Qed.
