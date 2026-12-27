(* BSIM7_9825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106895233268 ops=43066491 p=12 *)
Lemma bsim_9825_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_0LC0LE_0RB0RE_0RA1RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43066507). vm_cast_no_check (eq_refl (Some true)). Qed.
