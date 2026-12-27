(* BSIM7_7095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51537064778412 ops=21298946 p=8 *)
Lemma bsim_7095_00 : halts (TM_from_str "1RB0RD_0RC0LG_1LD0RG_0LE0LD_1RF1LD_1RA---_1RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21298962). vm_cast_no_check (eq_refl (Some true)). Qed.
