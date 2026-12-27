(* BSIM7_4388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2332560069871 ops=20649231 p=9 *)
Lemma bsim_4388_00 : halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_1RF1RE_1RB0RC_1RA0RG_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20649247). vm_cast_no_check (eq_refl (Some true)). Qed.
