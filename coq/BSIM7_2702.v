(* BSIM7_2702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142198268597 ops=24776569 p=12 *)
Lemma bsim_2702_00 : halts (TM_from_str "1RB1LE_1LC1RD_0LA0RB_0RE1RA_1LF0LB_0LG---_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24776585). vm_cast_no_check (eq_refl (Some true)). Qed.
