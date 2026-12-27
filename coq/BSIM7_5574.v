(* BSIM7_5574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25153393604 ops=26194948 p=6 *)
Lemma bsim_5574_00 : halts (TM_from_str "1RB1RG_0RC0LF_0RD---_1LE0LB_1LF1RA_1RA0LD_1RF1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26194964). vm_cast_no_check (eq_refl (Some true)). Qed.
