(* BSIM7_4089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302708468063 ops=43472277 p=12 *)
Lemma bsim_4089_00 : halts (TM_from_str "1RB---_0LC1LG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472293). vm_cast_no_check (eq_refl (Some true)). Qed.
