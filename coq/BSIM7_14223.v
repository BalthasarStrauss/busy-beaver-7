(* BSIM7_14223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33686796328050 ops=20386963 p=7 *)
Lemma bsim_14223_00 : halts (TM_from_str "1RB0RD_1RC1LF_1LD1RF_1LE0LD_0RC1LG_0RA0RC_0LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20386979). vm_cast_no_check (eq_refl (Some true)). Qed.
