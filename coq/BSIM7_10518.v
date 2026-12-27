(* BSIM7_10518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3682288480478 ops=44799834 p=6 *)
Lemma bsim_10518_00 : halts (TM_from_str "1RB0LG_1LC1RB_0LB1LD_1LE0RF_1LA0LE_1LB0RD_---0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44799850). vm_cast_no_check (eq_refl (Some true)). Qed.
