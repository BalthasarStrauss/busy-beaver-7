(* BSIM7_17882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21892088156443 ops=25066530 p=7 *)
Lemma bsim_17882_00 : halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_0LE1LD_1LB0LD_1RA0RF_---0RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25066546). vm_cast_no_check (eq_refl (Some true)). Qed.
