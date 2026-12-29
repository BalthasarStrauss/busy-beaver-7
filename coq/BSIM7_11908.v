(* BSIM7_11908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313501594618144 ops=34224995 p=12 *)
Lemma bsim_11908_00 : halts (TM_from_str "1RB---_1RC0LE_0RD1RB_1LE1RG_0LF1RC_1RA0LE_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34225011). vm_cast_no_check (eq_refl (Some true)). Qed.
