(* BSIM7_3549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38324924133409 ops=30827822 p=12 *)
Lemma bsim_3549_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA0RF_1LB0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827838). vm_cast_no_check (eq_refl (Some true)). Qed.
