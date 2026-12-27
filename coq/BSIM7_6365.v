(* BSIM7_6365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=275018282035671 ops=37770194 p=12 *)
Lemma bsim_6365_00 : halts (TM_from_str "1RB1RG_1LC0RD_0RE1LA_1RB1RC_0RB1RF_1RB---_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37770210). vm_cast_no_check (eq_refl (Some true)). Qed.
