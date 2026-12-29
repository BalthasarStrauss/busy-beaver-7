(* BSIM7_6796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18528234913 ops=210263993 p=12 *)
Lemma bsim_6796_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE0RA_0LB0LG_1LA0LC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 210264009). vm_cast_no_check (eq_refl (Some true)). Qed.
