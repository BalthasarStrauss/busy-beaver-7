(* BSIM7_16366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19222760947697 ops=20703074 p=12 *)
Lemma bsim_16366_00 : halts (TM_from_str "1RB1RF_0RC0RG_0RD1RF_1LE0LE_0LA0LD_1LE1RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20703090). vm_cast_no_check (eq_refl (Some true)). Qed.
