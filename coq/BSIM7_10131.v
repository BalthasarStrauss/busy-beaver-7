(* BSIM7_10131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173494499656755 ops=30998665 p=12 *)
Lemma bsim_10131_00 : halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LB1RG_0LD1RF_1RD0RF_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30998681). vm_cast_no_check (eq_refl (Some true)). Qed.
