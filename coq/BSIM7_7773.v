(* BSIM7_7773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41614936232895 ops=30284885 p=12 *)
Lemma bsim_7773_00 : halts (TM_from_str "1RB0LA_1RC1RD_0LD0RE_1RF1LA_0RB1RG_1LA1RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30284901). vm_cast_no_check (eq_refl (Some true)). Qed.
