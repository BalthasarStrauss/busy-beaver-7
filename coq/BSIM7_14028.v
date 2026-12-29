(* BSIM7_14028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15406616075436 ops=20083544 p=12 *)
Lemma bsim_14028_00 : halts (TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE0RC_1LA0LG_0LB1LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20083560). vm_cast_no_check (eq_refl (Some true)). Qed.
