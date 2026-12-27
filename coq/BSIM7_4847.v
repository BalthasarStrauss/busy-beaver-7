(* BSIM7_4847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200839107453311 ops=31875597 p=12 *)
Lemma bsim_4847_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD0RD_1RA0LB_0LD0RF_1RC1RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31875613). vm_cast_no_check (eq_refl (Some true)). Qed.
