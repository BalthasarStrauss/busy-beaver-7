(* BSIM7_17218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86876109449368 ops=20594056 p=12 *)
Lemma bsim_17218_00 : halts (TM_from_str "1RB1RE_0LC0RC_0RE1LD_1RA0LD_1LD1RF_0LF1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20594072). vm_cast_no_check (eq_refl (Some true)). Qed.
