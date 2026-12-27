(* BSIM7_2776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100935533478521 ops=34372552 p=12 *)
Lemma bsim_2776_00 : halts (TM_from_str "1RB0LB_1RC0LB_0RD0RG_1LD1RE_0RF1LA_1RA0LB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34372568). vm_cast_no_check (eq_refl (Some true)). Qed.
