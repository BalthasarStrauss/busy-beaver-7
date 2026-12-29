(* BSIM7_13028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115628326460590 ops=29039020 p=12 *)
Lemma bsim_13028_00 : halts (TM_from_str "1RB1RB_1RC0RG_1LD0RE_1RF0LE_1LD1RC_---0RB_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29039036). vm_cast_no_check (eq_refl (Some true)). Qed.
