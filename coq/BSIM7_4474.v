(* BSIM7_4474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51099903194971 ops=31163661 p=12 *)
Lemma bsim_4474_00 : halts (TM_from_str "1RB1LF_0LC1LB_1RD1LA_0RE0RD_1LA1RD_1RE1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31163677). vm_cast_no_check (eq_refl (Some true)). Qed.
