(* BSIM7_9115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290820970251586 ops=26509849 p=12 *)
Lemma bsim_9115_00 : halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD0LE_0LF0LG_1RB0RD_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26509865). vm_cast_no_check (eq_refl (Some true)). Qed.
