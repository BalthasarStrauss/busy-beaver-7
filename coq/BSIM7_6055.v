(* BSIM7_6055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=513012172496547 ops=37329969 p=12 *)
Lemma bsim_6055_00 : halts (TM_from_str "1RB0LF_1RC1RE_1RD---_0RE0RG_1LF1RA_0LB1LE_1LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37329985). vm_cast_no_check (eq_refl (Some true)). Qed.
