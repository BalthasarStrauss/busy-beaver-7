(* BSIM7_2272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71107549286547 ops=31813402 p=10 *)
Lemma bsim_2272_00 : halts (TM_from_str "1RB1LF_1RC---_1RD1RE_1LE0RG_1RC0LA_0LG0LF_1RA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31813418). vm_cast_no_check (eq_refl (Some true)). Qed.
