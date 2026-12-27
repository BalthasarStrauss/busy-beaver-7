(* BSIM7_9828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106912010458 ops=43066503 p=12 *)
Lemma bsim_9828_00 : halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LB0LG_0RA0RF_0LC0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43066519). vm_cast_no_check (eq_refl (Some true)). Qed.
