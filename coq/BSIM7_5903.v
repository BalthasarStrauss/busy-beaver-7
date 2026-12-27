(* BSIM7_5903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=741029587127642 ops=37034097 p=12 *)
Lemma bsim_5903_00 : halts (TM_from_str "1RB1RG_1LC0RD_1LG1LA_1LE0RE_1RF---_0LF0RG_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37034113). vm_cast_no_check (eq_refl (Some true)). Qed.
