(* BSIM7_10595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219516504325381 ops=27387036 p=12 *)
Lemma bsim_10595_00 : halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE0RG_1LE1LF_0RA0RE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27387052). vm_cast_no_check (eq_refl (Some true)). Qed.
