(* BSIM7_9498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74227300443666 ops=42598015 p=12 *)
Lemma bsim_9498_00 : halts (TM_from_str "1RB0RC_0LA---_1RD0LC_1LE0RE_1RF1LC_1LC1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598031). vm_cast_no_check (eq_refl (Some true)). Qed.
