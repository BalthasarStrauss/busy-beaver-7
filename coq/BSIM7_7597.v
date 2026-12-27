(* BSIM7_7597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106526845400714 ops=25409114 p=12 *)
Lemma bsim_7597_00 : halts (TM_from_str "1RB0LD_1LC0RC_1RD0LC_0LE1RF_1RA1LC_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25409130). vm_cast_no_check (eq_refl (Some true)). Qed.
