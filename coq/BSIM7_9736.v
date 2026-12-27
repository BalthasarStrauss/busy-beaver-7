(* BSIM7_9736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256660631499 ops=42758782 p=12 *)
Lemma bsim_9736_00 : halts (TM_from_str "1RB1RE_0RC1LF_1LD0RF_1LE1RC_1RC0LB_1LA1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42758798). vm_cast_no_check (eq_refl (Some true)). Qed.
