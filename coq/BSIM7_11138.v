(* BSIM7_11138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200135797357640 ops=39167241 p=12 *)
Lemma bsim_11138_00 : halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB0LF_0RB0LE_0LG0LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39167257). vm_cast_no_check (eq_refl (Some true)). Qed.
