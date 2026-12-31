(* BSIM7_17480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33659631817157 ops=22944209 p=12 *)
Lemma bsim_17480_00 : halts (TM_from_str "1RB0RG_0RC1RF_1LD0RD_0LE0LD_1RF1LD_1RA---_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22944225). vm_cast_no_check (eq_refl (Some true)). Qed.
