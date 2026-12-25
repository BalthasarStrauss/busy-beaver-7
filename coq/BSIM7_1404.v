(* BSIM7_1404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27460162940750 ops=20898783 p=12 *)
Lemma bsim_1404_00 : halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1RE0RG_1LB0RF_0LB0LD_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20898799). vm_cast_no_check (eq_refl (Some true)). Qed.
