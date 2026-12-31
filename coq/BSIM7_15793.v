(* BSIM7_15793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907592671889 ops=23903785 p=4 *)
Lemma bsim_15793_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0LF_1RE0RA_1LF1RG_1RC1LC_1LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23903801). vm_cast_no_check (eq_refl (Some true)). Qed.
