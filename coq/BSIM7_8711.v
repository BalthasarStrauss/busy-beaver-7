(* BSIM7_8711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30210560506 ops=40445194 p=12 *)
Lemma bsim_8711_00 : halts (TM_from_str "1RB0RE_1LC0RB_0RE1LD_1LB0LF_1LE1RA_1LG---_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40445210). vm_cast_no_check (eq_refl (Some true)). Qed.
