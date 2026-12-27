(* BSIM7_10461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222441387058672 ops=44608947 p=12 *)
Lemma bsim_10461_00 : halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RA1RB_1RG0RF_1RG---_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44608963). vm_cast_no_check (eq_refl (Some true)). Qed.
