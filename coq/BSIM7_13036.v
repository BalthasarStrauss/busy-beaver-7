(* BSIM7_13036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8539287718359 ops=30122274 p=8 *)
Lemma bsim_13036_00 : halts (TM_from_str "1RB0RE_0RC1RG_1RD1LE_0LE---_1RA1LF_1RF0LC_1RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30122290). vm_cast_no_check (eq_refl (Some true)). Qed.
