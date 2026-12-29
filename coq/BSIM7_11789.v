(* BSIM7_11789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38928843761 ops=23653527 p=12 *)
Lemma bsim_11789_00 : halts (TM_from_str "1RB1RD_0LC1RD_1RF1LD_1RE1LG_0LC0RB_1RB---_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.
