(* BSIM7_3384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=259049576990834 ops=38736033 p=10 *)
Lemma bsim_3384_00 : halts (TM_from_str "1RB0LG_1RC0RB_1RD1RB_1RE1LF_1LD---_0LA0LD_0LB1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38736049). vm_cast_no_check (eq_refl (Some true)). Qed.
