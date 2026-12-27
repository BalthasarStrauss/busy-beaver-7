(* BSIM7_7195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=356062485856752 ops=34301426 p=12 *)
Lemma bsim_7195_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LG0LC_0LA0RC_1RE0RB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34301442). vm_cast_no_check (eq_refl (Some true)). Qed.
