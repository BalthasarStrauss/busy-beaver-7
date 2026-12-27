(* BSIM7_9770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111753255056 ops=42826565 p=12 *)
Lemma bsim_9770_00 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0RF_1LE1LC_0RG1LF_0LD0LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42826581). vm_cast_no_check (eq_refl (Some true)). Qed.
