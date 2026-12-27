(* BSIM7_6315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528647799035 ops=29471569 p=12 *)
Lemma bsim_6315_00 : halts (TM_from_str "1RB0LF_1LC0RE_0RD0LC_0LB1LA_0LE1RF_1RG---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471585). vm_cast_no_check (eq_refl (Some true)). Qed.
