(* BSIM7_13045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97654247739140 ops=31747951 p=10 *)
Lemma bsim_13045_00 : halts (TM_from_str "1RB---_0RC1LE_1RD1RC_1LB0LE_1LF0RG_1LG0LD_0LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31747967). vm_cast_no_check (eq_refl (Some true)). Qed.
