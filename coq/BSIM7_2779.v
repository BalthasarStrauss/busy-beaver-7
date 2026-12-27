(* BSIM7_2779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123791683872775 ops=34887917 p=12 *)
Lemma bsim_2779_00 : halts (TM_from_str "1RB1RF_0RC1LE_1LD0LB_0LE---_1RF0LB_1RG0RD_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34887933). vm_cast_no_check (eq_refl (Some true)). Qed.
