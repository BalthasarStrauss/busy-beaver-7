(* BSIM7_5104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60317715946312 ops=23166749 p=12 *)
Lemma bsim_5104_00 : halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_0LC1LA_1RF1RB_1RB---_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166765). vm_cast_no_check (eq_refl (Some true)). Qed.
