(* BSIM7_8044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22903531261493 ops=28832626 p=12 *)
Lemma bsim_8044_00 : halts (TM_from_str "1RB0LF_0RC1LB_1RD0LA_0RE0RA_1LF0RG_1LA1LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28832642). vm_cast_no_check (eq_refl (Some true)). Qed.
