(* BSIM7_4939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114717375817 ops=29493833 p=11 *)
Lemma bsim_4939_00 : halts (TM_from_str "1RB1LF_0LC0RA_---0LD_1RA1LE_1LA1RG_1RE1LB_0RE1LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 29493849). vm_cast_no_check (eq_refl (Some true)). Qed.
