(* BSIM7_16903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353526212586 ops=20551088 p=12 *)
Lemma bsim_16903_00 : halts (TM_from_str "1RB---_1LB0LC_1LD1RC_0LE1LD_1RF0LF_0RG1LG_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20551104). vm_cast_no_check (eq_refl (Some true)). Qed.
