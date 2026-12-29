(* BSIM7_12007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528675967222 ops=29471573 p=12 *)
Lemma bsim_12007_00 : halts (TM_from_str "1RB1LD_0LC0LD_1LE0RD_1LB---_1RF0LA_0RG0RF_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
