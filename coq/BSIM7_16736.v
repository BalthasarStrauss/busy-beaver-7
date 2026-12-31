(* BSIM7_16736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18802732191688 ops=21870248 p=10 *)
Lemma bsim_16736_00 : halts (TM_from_str "1RB1RF_1LC1LB_0RD0LB_---1LE_1RA0RC_0RA1RG_1RF1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21870264). vm_cast_no_check (eq_refl (Some true)). Qed.
