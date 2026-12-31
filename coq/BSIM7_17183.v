(* BSIM7_17183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29751883201533 ops=23961970 p=12 *)
Lemma bsim_17183_00 : halts (TM_from_str "1RB0LG_1RC0RC_1LD1RB_1RC1LE_1LC1LF_1LA1LD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23961986). vm_cast_no_check (eq_refl (Some true)). Qed.
