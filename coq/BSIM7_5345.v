(* BSIM7_5345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76016630466446 ops=20594056 p=12 *)
Lemma bsim_5345_00 : halts (TM_from_str "1RB1RE_0LC0LF_0RE1LD_1RA0LD_1LD1RF_0RC1RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20594072). vm_cast_no_check (eq_refl (Some true)). Qed.
