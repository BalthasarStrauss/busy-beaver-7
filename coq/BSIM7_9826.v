(* BSIM7_9826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106912010473 ops=43066503 p=12 *)
Lemma bsim_9826_00 : halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LB0LF_0RA0RF_0LC1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43066519). vm_cast_no_check (eq_refl (Some true)). Qed.
