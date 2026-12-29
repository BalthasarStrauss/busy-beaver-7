(* BSIM7_12537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672581548289 ops=34103007 p=7 *)
Lemma bsim_12537_00 : halts (TM_from_str "1RB1RB_0RC1LG_1LB0LD_1LE---_1RA0LF_0LB1LD_1LE0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
