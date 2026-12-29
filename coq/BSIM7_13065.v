(* BSIM7_13065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68827692611 ops=33888015 p=6 *)
Lemma bsim_13065_00 : halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_1LC1RB_1RA1LE_---0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33888031). vm_cast_no_check (eq_refl (Some true)). Qed.
