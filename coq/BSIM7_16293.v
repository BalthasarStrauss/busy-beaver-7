(* BSIM7_16293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15709561394539 ops=21200447 p=12 *)
Lemma bsim_16293_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LB1LA_1RE---_0RC0RF_0RA0RG_0LG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21200463). vm_cast_no_check (eq_refl (Some true)). Qed.
