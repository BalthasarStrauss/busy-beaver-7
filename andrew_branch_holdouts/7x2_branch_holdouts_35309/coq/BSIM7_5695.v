(* BSIM7_5695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109889 ops=88783930 p=9 *)
Lemma bsim_5695_00 : halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RB0RD_1RF1LG_0RC1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
