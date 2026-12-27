(* BSIM7_9970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152614784854455 ops=43587366 p=10 *)
Lemma bsim_9970_00 : halts (TM_from_str "1RB0RA_1RC1LA_1LD0LA_1LE0LD_1RA0LF_0LA1LG_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43587382). vm_cast_no_check (eq_refl (Some true)). Qed.
