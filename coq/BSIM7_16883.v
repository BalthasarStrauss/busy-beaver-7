(* BSIM7_16883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42358284077703 ops=23270114 p=12 *)
Lemma bsim_16883_00 : halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_0LA1LB_1RG0LD_1RA0RF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23270130). vm_cast_no_check (eq_refl (Some true)). Qed.
