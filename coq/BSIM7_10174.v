(* BSIM7_10174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78839175592942 ops=37421947 p=12 *)
Lemma bsim_10174_00 : halts (TM_from_str "1RB1LB_1LC0LA_1LD1LA_1LE1RF_1RD---_1LA0RG_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37421963). vm_cast_no_check (eq_refl (Some true)). Qed.
