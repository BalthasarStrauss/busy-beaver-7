(* BSIM7_3769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37386323174 ops=32425220 p=12 *)
Lemma bsim_3769_00 : halts (TM_from_str "1RB1LA_0LC1RG_1RF1LD_1LE1RD_1RF0LA_---0RB_1RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425236). vm_cast_no_check (eq_refl (Some true)). Qed.
