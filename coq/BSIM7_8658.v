(* BSIM7_8658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=594355482971376 ops=40293886 p=12 *)
Lemma bsim_8658_00 : halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1LE1LC_1RA0RG_1LB1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40293902). vm_cast_no_check (eq_refl (Some true)). Qed.
