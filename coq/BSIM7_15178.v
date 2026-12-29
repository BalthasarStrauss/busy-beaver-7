(* BSIM7_15178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52988085953741 ops=26237656 p=12 *)
Lemma bsim_15178_00 : halts (TM_from_str "1RB0RD_1RC0RG_0LD0LC_1RE1LC_0RF1RA_1LG0RD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26237672). vm_cast_no_check (eq_refl (Some true)). Qed.
