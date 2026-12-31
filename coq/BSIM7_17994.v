(* BSIM7_17994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36565877214106 ops=20015121 p=12 *)
Lemma bsim_17994_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0LG_0RF1RD_1RB1LA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20015137). vm_cast_no_check (eq_refl (Some true)). Qed.
