(* BSIM7_7443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7538063449498 ops=22160159 p=12 *)
Lemma bsim_7443_00 : halts (TM_from_str "1RB0RG_1LC0LC_0LD1LB_0RE1RA_1RF---_1LC0LG_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22160175). vm_cast_no_check (eq_refl (Some true)). Qed.
