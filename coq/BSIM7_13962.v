(* BSIM7_13962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22146194049 ops=21403816 p=12 *)
Lemma bsim_13962_00 : halts (TM_from_str "1RB1LE_1RC1RE_1RD0RD_0LA0RA_1LG0LF_1LB0LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21403832). vm_cast_no_check (eq_refl (Some true)). Qed.
