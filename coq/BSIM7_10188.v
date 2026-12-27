(* BSIM7_10188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84765572929 ops=40359921 p=12 *)
Lemma bsim_10188_00 : halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LC1LC_0RA0RB_1LA0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40359937). vm_cast_no_check (eq_refl (Some true)). Qed.
