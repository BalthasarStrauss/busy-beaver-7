(* BSIM7_8715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=245731660069020 ops=40474407 p=12 *)
Lemma bsim_8715_00 : halts (TM_from_str "1RB---_1LC0RD_1RG1RD_1RE0LE_1RF1LE_0RB1LD_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40474423). vm_cast_no_check (eq_refl (Some true)). Qed.
