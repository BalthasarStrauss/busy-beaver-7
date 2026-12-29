(* BSIM7_13621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64049503864 ops=21594966 p=12 *)
Lemma bsim_13621_00 : halts (TM_from_str "1RB1LB_1LC1RE_1RF1LD_1LA0RE_---0LF_1LB1RG_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21594982). vm_cast_no_check (eq_refl (Some true)). Qed.
