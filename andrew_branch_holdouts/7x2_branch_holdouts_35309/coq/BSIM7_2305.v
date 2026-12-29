(* BSIM7_2305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12508605188 ops=13843533 p=12 *)
Lemma bsim_2305_00 : halts (TM_from_str "1RB1LA_1LC0RF_---1LD_1RE1LG_0RA0LA_1RD1RF_1LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13843549). vm_cast_no_check (eq_refl (Some true)). Qed.
