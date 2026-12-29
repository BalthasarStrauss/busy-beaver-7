(* BSIM7_2369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44074611859 ops=14548020 p=10 *)
Lemma bsim_2369_00 : halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LB0RE_0LF0LD_0RA0LB_1RC0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 14548036). vm_cast_no_check (eq_refl (Some true)). Qed.
