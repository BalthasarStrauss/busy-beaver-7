(* BSIM7_14226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368895188267 ops=20692226 p=8 *)
Lemma bsim_14226_00 : halts (TM_from_str "1RB0RG_0RC---_0RD1LC_1LE1RA_1LF0LF_1RC0LE_1RC0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20692242). vm_cast_no_check (eq_refl (Some true)). Qed.
