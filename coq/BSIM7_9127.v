(* BSIM7_9127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188226524975967 ops=28027899 p=12 *)
Lemma bsim_9127_00 : halts (TM_from_str "1RB0RE_1LC---_1RD0LD_0LE1RF_1RF1LE_1RG0RC_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28027915). vm_cast_no_check (eq_refl (Some true)). Qed.
