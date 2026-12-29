(* BSIM7_12358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92120988105546 ops=33605834 p=12 *)
Lemma bsim_12358_00 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF0RE_0RC1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.
