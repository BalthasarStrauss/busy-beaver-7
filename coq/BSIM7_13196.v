(* BSIM7_13196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8016842940927 ops=30555142 p=8 *)
Lemma bsim_13196_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE1LB_1RB1LF_0LA---_1RB0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30555158). vm_cast_no_check (eq_refl (Some true)). Qed.
