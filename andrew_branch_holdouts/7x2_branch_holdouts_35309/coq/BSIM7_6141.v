(* BSIM7_6141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208496976733 ops=90700282 p=12 *)
Lemma bsim_6141_00 : halts (TM_from_str "1RB---_1LC0RD_1LF1LA_0LB0RE_1RD1LG_1LE1LD_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90700298). vm_cast_no_check (eq_refl (Some true)). Qed.
