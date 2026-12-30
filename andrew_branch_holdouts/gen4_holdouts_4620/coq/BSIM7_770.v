(* BSIM7_770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23641242880 ops=359766589 p=12 *)
Lemma bsim_770_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 359766605). vm_cast_no_check (eq_refl (Some true)). Qed.
