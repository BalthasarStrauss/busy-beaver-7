(* BSIM7_15367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160557391561925 ops=26444532 p=12 *)
Lemma bsim_15367_00 : halts (TM_from_str "1RB0RA_1LC1LB_0LG0LD_0LE1LA_1RF---_1LB1RD_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26444548). vm_cast_no_check (eq_refl (Some true)). Qed.
