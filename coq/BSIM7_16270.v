(* BSIM7_16270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72409623140863 ops=20178437 p=7 *)
Lemma bsim_16270_00 : halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_0LB0LE_1LF1LD_0LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20178453). vm_cast_no_check (eq_refl (Some true)). Qed.
