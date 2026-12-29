(* BSIM7_1108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36637571783 ops=2243742 p=12 *)
Lemma bsim_1108_00 : halts (TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RD0RE_1LF1RA_0LG---_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2243758). vm_cast_no_check (eq_refl (Some true)). Qed.
