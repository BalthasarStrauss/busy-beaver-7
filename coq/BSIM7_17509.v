(* BSIM7_17509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15481441749733 ops=24609649 p=8 *)
Lemma bsim_17509_00 : halts (TM_from_str "1RB1LB_1LC0LC_1RG1LD_1LE0LA_1RF1RE_1LC0RE_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
