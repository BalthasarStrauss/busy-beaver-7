(* BSIM7_16484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73599143083 ops=21989596 p=8 *)
Lemma bsim_16484_00 : halts (TM_from_str "1RB0RF_0RC0LD_1LA0RA_0LG1LE_0LA0LB_1RA---_0LC1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21989612). vm_cast_no_check (eq_refl (Some true)). Qed.
