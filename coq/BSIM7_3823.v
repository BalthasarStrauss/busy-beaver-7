(* BSIM7_3823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31679286262352 ops=25850744 p=12 *)
Lemma bsim_3823_00 : halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_1RE1LC_0RB0RE_1LD1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25850760). vm_cast_no_check (eq_refl (Some true)). Qed.
