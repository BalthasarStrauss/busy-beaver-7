(* BSIM7_13296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9803941048076 ops=20872759 p=12 *)
Lemma bsim_13296_00 : halts (TM_from_str "1RB1RE_1LC0LG_0LE1LD_0LC0LB_0RF0LD_1RA0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20872775). vm_cast_no_check (eq_refl (Some true)). Qed.
