(* BSIM7_2175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851522726542 ops=30718261 p=12 *)
Lemma bsim_2175_00 : halts (TM_from_str "1RB0RA_0LC0LG_1LF1RD_1LE---_0LA0RF_1RA1LB_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718277). vm_cast_no_check (eq_refl (Some true)). Qed.
