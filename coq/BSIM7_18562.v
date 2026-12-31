(* BSIM7_18562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26171881467 ops=23557559 p=12 *)
Lemma bsim_18562_00 : halts (TM_from_str "1RB0LC_1LC0RE_0LA1RD_1LA0RD_0RF1RB_0LB0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23557575). vm_cast_no_check (eq_refl (Some true)). Qed.
