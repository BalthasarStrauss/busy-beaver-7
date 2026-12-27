(* BSIM7_7859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254842642387617 ops=32724184 p=12 *)
Lemma bsim_7859_00 : halts (TM_from_str "1RB0RE_1LB1LC_0LD1LF_1LE1RB_1RA0RE_0LC0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32724200). vm_cast_no_check (eq_refl (Some true)). Qed.
