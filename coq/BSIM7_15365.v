(* BSIM7_15365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188917263 ops=26434207 p=12 *)
Lemma bsim_15365_00 : halts (TM_from_str "1RB1LD_1LC1LG_0RE0LD_1LB---_0RF1RE_0LB1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26434223). vm_cast_no_check (eq_refl (Some true)). Qed.
