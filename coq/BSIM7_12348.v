(* BSIM7_12348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74711049451 ops=32413185 p=12 *)
Lemma bsim_12348_00 : halts (TM_from_str "1RB0RC_1LB1RA_1LD1RC_0LA1LE_1LG1LF_1RB0RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413201). vm_cast_no_check (eq_refl (Some true)). Qed.
