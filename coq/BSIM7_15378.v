(* BSIM7_15378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142215886876897 ops=20752354 p=12 *)
Lemma bsim_15378_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RG_---0LF_1RA1LG_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20752370). vm_cast_no_check (eq_refl (Some true)). Qed.
