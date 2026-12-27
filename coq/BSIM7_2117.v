(* BSIM7_2117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41702358700668 ops=30007685 p=12 *)
Lemma bsim_2117_00 : halts (TM_from_str "1RB0RG_0RC1RD_1LD0LG_0LE1LD_0LF0LD_1RG---_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30007701). vm_cast_no_check (eq_refl (Some true)). Qed.
