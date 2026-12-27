(* BSIM7_7288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317270518617732 ops=29938327 p=12 *)
Lemma bsim_7288_00 : halts (TM_from_str "1RB0LF_1LC0RE_1RE1LD_0LC0LG_0RA0LE_1LA1LC_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29938343). vm_cast_no_check (eq_refl (Some true)). Qed.
