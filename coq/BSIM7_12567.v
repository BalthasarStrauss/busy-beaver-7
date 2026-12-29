(* BSIM7_12567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80096129168 ops=39585860 p=12 *)
Lemma bsim_12567_00 : halts (TM_from_str "1RB0LD_1RC1RF_0LD0RE_0LG1LE_1LA0LB_0RB1RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39585876). vm_cast_no_check (eq_refl (Some true)). Qed.
