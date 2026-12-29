(* BSIM7_14252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32260528149922 ops=23185836 p=7 *)
Lemma bsim_14252_00 : halts (TM_from_str "1RB1RG_0LC1RF_1RD1LB_1RE0RG_1RA0RD_---1LC_1LB0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23185852). vm_cast_no_check (eq_refl (Some true)). Qed.
