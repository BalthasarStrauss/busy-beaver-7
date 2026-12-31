(* BSIM7_15785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34320430219057 ops=22624284 p=12 *)
Lemma bsim_15785_00 : halts (TM_from_str "1RB1LE_0RC1RE_0RD1RD_1LE1RA_1LF0RG_0LB0LF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22624300). vm_cast_no_check (eq_refl (Some true)). Qed.
