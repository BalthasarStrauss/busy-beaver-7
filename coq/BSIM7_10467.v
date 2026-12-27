(* BSIM7_10467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2497090216936 ops=44634851 p=7 *)
Lemma bsim_10467_00 : halts (TM_from_str "1RB0LE_0RC0RE_1RD0RA_1LA1LE_1RF1RG_1LG---_1RC0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44634867). vm_cast_no_check (eq_refl (Some true)). Qed.
