(* BSIM7_1335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28450635400717 ops=21415870 p=10 *)
Lemma bsim_1335_00 : halts (TM_from_str "1RB0LE_0RC1RE_1RD1RF_1LB---_1RG0LF_0RA1LA_0LF1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
