(* BSIM7_12967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7538063449498 ops=22160159 p=12 *)
Lemma bsim_12967_00 : halts (TM_from_str "1RB---_1LC0LF_0LE1LD_1LC0LC_0RA1RG_1RE1RF_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22160175). vm_cast_no_check (eq_refl (Some true)). Qed.
