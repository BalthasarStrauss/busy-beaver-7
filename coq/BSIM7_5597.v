(* BSIM7_5597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528732303598 ops=29471585 p=12 *)
Lemma bsim_5597_00 : halts (TM_from_str "1RB0LG_1LC0RE_0LD0LC_0RE1RB_1LF1RG_0RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
