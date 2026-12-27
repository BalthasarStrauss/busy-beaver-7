(* BSIM7_6717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17650036420 ops=28185004 p=8 *)
Lemma bsim_6717_00 : halts (TM_from_str "1RB0RE_1LC0LF_1LD0LC_1RA0LC_1RF---_0RG0LF_0RD1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28185020). vm_cast_no_check (eq_refl (Some true)). Qed.
