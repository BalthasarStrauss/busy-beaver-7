(* BSIM7_13672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44915719130198 ops=20386962 p=7 *)
Lemma bsim_13672_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LD1LA_1LE0LD_0RC1LG_0RA0RC_---0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20386978). vm_cast_no_check (eq_refl (Some true)). Qed.
