(* BSIM7_5617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=497252069211 ops=31827751 p=9 *)
Lemma bsim_5617_00 : halts (TM_from_str "1RB1LA_1RC0LB_1LD0RG_0RA1LE_0RF0RA_---0LA_0RD0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31827767). vm_cast_no_check (eq_refl (Some true)). Qed.
