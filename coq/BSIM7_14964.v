(* BSIM7_14964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60610659222522 ops=23418186 p=12 *)
Lemma bsim_14964_00 : halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LC_1RB1LF_1LG1LE_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23418202). vm_cast_no_check (eq_refl (Some true)). Qed.
