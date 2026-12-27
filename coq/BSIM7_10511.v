(* BSIM7_10511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195204346093129 ops=44784529 p=12 *)
Lemma bsim_10511_00 : halts (TM_from_str "1RB---_0RC1RB_0RD1LG_1RE1RG_1LF1RA_0RB0LG_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44784545). vm_cast_no_check (eq_refl (Some true)). Qed.
