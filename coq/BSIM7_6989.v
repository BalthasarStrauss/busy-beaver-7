(* BSIM7_6989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31402440799381 ops=28320397 p=12 *)
Lemma bsim_6989_00 : halts (TM_from_str "1RB0RD_0RC1RG_1RD0LC_0RE1RF_1LE1LC_1RA0LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28320413). vm_cast_no_check (eq_refl (Some true)). Qed.
