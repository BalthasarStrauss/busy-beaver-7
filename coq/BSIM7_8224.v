(* BSIM7_8224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=798434633320577 ops=38480298 p=9 *)
Lemma bsim_8224_00 : halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1RE0LD_0RB0RF_1LA0LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38480314). vm_cast_no_check (eq_refl (Some true)). Qed.
