(* BSIM7_18313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66055185239 ops=22667220 p=8 *)
Lemma bsim_18313_00 : halts (TM_from_str "1RB1RC_1LC0RF_1RE0LD_1LB0LB_1RA0RE_1LG1RG_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22667236). vm_cast_no_check (eq_refl (Some true)). Qed.
