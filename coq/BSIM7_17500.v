(* BSIM7_17500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42340959224930 ops=24520456 p=8 *)
Lemma bsim_17500_00 : halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE0LG_0LB1RF_1LA0RF_1RG0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24520472). vm_cast_no_check (eq_refl (Some true)). Qed.
