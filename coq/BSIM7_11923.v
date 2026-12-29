(* BSIM7_11923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039966033990 ops=35728424 p=12 *)
Lemma bsim_11923_00 : halts (TM_from_str "1RB0LD_0RC1RE_0LD0RG_1LA1LD_0LF0RA_---1RA_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728440). vm_cast_no_check (eq_refl (Some true)). Qed.
