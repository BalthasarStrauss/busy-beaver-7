(* BSIM7_13993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160137738510066 ops=23240199 p=12 *)
Lemma bsim_13993_00 : halts (TM_from_str "1RB1LE_0RC0LG_1LD0LA_0LE1LF_0RF0LD_1RA1LB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23240215). vm_cast_no_check (eq_refl (Some true)). Qed.
