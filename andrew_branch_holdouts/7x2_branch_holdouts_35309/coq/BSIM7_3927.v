(* BSIM7_3927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84050906039324 ops=36179579 p=12 *)
Lemma bsim_3927_00 : halts (TM_from_str "1RB0LG_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179595). vm_cast_no_check (eq_refl (Some true)). Qed.
