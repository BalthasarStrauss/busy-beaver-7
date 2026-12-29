(* BSIM7_13822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368895193731 ops=22282556 p=12 *)
Lemma bsim_13822_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1LE1LG_0LF0RB_1RA0LB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282572). vm_cast_no_check (eq_refl (Some true)). Qed.
