(* BSIM7_4779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23475717724293 ops=23417339 p=12 *)
Lemma bsim_4779_00 : halts (TM_from_str "1RB1RD_0RC0RD_1LA1RG_1LE1RA_0LF0LE_1RA0LA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417355). vm_cast_no_check (eq_refl (Some true)). Qed.
