(* BSIM7_16322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54975668771377 ops=21309817 p=10 *)
Lemma bsim_16322_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0LD_1RD1RG_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21309833). vm_cast_no_check (eq_refl (Some true)). Qed.
