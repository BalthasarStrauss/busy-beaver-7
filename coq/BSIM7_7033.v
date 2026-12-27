(* BSIM7_7033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696829986117 ops=33605835 p=12 *)
Lemma bsim_7033_00 : halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0RE0LE_0LB0RF_0LD---_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605851). vm_cast_no_check (eq_refl (Some true)). Qed.
