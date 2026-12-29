(* BSIM7_5171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13354589062625 ops=85655177 p=8 *)
Lemma bsim_5171_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1RF_0LC0RG_1RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 85655193). vm_cast_no_check (eq_refl (Some true)). Qed.
