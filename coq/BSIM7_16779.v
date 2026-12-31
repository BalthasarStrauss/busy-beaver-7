(* BSIM7_16779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33382966098 ops=20301728 p=12 *)
Lemma bsim_16779_00 : halts (TM_from_str "1RB0LB_1LC1LD_1RD1RA_1LA1LE_0LB1RF_---1RG_1RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20301744). vm_cast_no_check (eq_refl (Some true)). Qed.
