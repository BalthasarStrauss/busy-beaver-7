(* BSIM7_5616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109891 ops=88783930 p=9 *)
Lemma bsim_5616_00 : halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LG1LE_1LA1RE_1RD0RE_1RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
