(* BSIM7_15821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26759013958058 ops=27469862 p=10 *)
Lemma bsim_15821_00 : halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_---0RE_0LF1LE_1LB0LE_0RF1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27469878). vm_cast_no_check (eq_refl (Some true)). Qed.
