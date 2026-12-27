(* BSIM7_5029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50923298921361 ops=28846097 p=8 *)
Lemma bsim_5029_00 : halts (TM_from_str "1RB0RE_0RC0LC_1RD0LE_1LC1RF_1LC0LE_0RG---_1RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28846113). vm_cast_no_check (eq_refl (Some true)). Qed.
