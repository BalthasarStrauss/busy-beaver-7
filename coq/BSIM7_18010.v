(* BSIM7_18010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30100457264743 ops=20240679 p=8 *)
Lemma bsim_18010_00 : halts (TM_from_str "1RB0RE_1LC0RC_1RF1LD_1RA0LD_0LB1RC_0RD1RG_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20240695). vm_cast_no_check (eq_refl (Some true)). Qed.
