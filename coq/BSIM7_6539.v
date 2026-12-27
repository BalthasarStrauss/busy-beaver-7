(* BSIM7_6539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25295336067667 ops=26861883 p=12 *)
Lemma bsim_6539_00 : halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0RB1LE_0LF0LD_1LC0LG_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26861899). vm_cast_no_check (eq_refl (Some true)). Qed.
