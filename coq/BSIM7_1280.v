(* BSIM7_1280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24836708704770 ops=20439224 p=12 *)
Lemma bsim_1280_00 : halts (TM_from_str "1RB1LB_0RC1RF_1LD1RE_1LE1LD_1RB0LD_0RG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20439240). vm_cast_no_check (eq_refl (Some true)). Qed.
