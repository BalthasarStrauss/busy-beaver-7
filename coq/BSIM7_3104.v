(* BSIM7_3104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44692811370163 ops=37224520 p=9 *)
Lemma bsim_3104_00 : halts (TM_from_str "1RB0LF_1RC0RF_1LD0RA_1LB1LE_1LG0LD_1RA0RC_---0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37224536). vm_cast_no_check (eq_refl (Some true)). Qed.
