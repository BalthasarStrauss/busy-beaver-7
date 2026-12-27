(* BSIM7_2636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92120953753271 ops=33605834 p=12 *)
Lemma bsim_2636_00 : halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0RE0LE_1LF1LC_1RD---_0RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.
