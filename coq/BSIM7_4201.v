(* BSIM7_4201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92559433001197 ops=26036074 p=10 *)
Lemma bsim_4201_00 : halts (TM_from_str "1RB0LG_1RC1LG_1LD1RA_0LA1LE_---1LF_1RA0LD_1LB0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26036090). vm_cast_no_check (eq_refl (Some true)). Qed.
