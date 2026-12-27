(* BSIM7_8488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147138495212 ops=40117011 p=9 *)
Lemma bsim_8488_00 : halts (TM_from_str "1RB---_0RC1RG_0LD1RG_0RE0LC_1RF0RA_1LF1RB_1LD0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40117027). vm_cast_no_check (eq_refl (Some true)). Qed.
