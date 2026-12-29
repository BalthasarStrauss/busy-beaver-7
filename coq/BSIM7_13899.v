(* BSIM7_13899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18812507313370 ops=22891795 p=12 *)
Lemma bsim_13899_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LA0LD_1LE1LD_0LF0LA_1LG0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22891811). vm_cast_no_check (eq_refl (Some true)). Qed.
