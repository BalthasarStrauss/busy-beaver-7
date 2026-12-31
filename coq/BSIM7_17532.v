(* BSIM7_17532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60445642784257 ops=20751315 p=12 *)
Lemma bsim_17532_00 : halts (TM_from_str "1RB0LE_1RC---_1RD1RG_1LA0RA_1LG0LF_0LF0LC_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20751331). vm_cast_no_check (eq_refl (Some true)). Qed.
