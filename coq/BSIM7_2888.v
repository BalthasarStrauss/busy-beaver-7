(* BSIM7_2888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=277077410455927 ops=36074854 p=10 *)
Lemma bsim_2888_00 : halts (TM_from_str "1RB1LA_1LC0LD_---1LA_0RA1LE_1RF1LB_1LB1RG_0RF1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36074870). vm_cast_no_check (eq_refl (Some true)). Qed.
