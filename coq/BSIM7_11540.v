(* BSIM7_11540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431576886765 ops=28246190 p=12 *)
Lemma bsim_11540_00 : halts (TM_from_str "1RB1LE_1LC0LD_1LE1LA_---1LB_1LF0RE_1RG0LG_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28246206). vm_cast_no_check (eq_refl (Some true)). Qed.
