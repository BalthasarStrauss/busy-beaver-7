(* BSIM7_17667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15058317687235 ops=24846775 p=9 *)
Lemma bsim_17667_00 : halts (TM_from_str "1RB1RG_1RC0LE_1RD0RF_1LB0RB_0LB0LD_1LG---_1RA1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24846791). vm_cast_no_check (eq_refl (Some true)). Qed.
