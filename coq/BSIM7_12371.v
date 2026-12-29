(* BSIM7_12371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50527925339685 ops=35039640 p=12 *)
Lemma bsim_12371_00 : halts (TM_from_str "1RB1RC_1RC---_0RD0LD_0RE1RB_1RF0RE_1LG0LA_0LG0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35039656). vm_cast_no_check (eq_refl (Some true)). Qed.
