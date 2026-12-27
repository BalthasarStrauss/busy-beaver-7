(* BSIM7_5738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42246136611529 ops=22336845 p=12 *)
Lemma bsim_5738_00 : halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_0LE1LB_1LC1LG_0RA0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22336861). vm_cast_no_check (eq_refl (Some true)). Qed.
