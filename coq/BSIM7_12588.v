(* BSIM7_12588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35968789196 ops=40758234 p=6 *)
Lemma bsim_12588_00 : halts (TM_from_str "1RB0RG_0LC0RA_0RD1LD_0LE---_1RA0LF_1LE1LF_1LB0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40758250). vm_cast_no_check (eq_refl (Some true)). Qed.
