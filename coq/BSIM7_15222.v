(* BSIM7_15222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61274642410054 ops=23098995 p=12 *)
Lemma bsim_15222_00 : halts (TM_from_str "1RB0LG_1LC1RE_0LD0LD_1LE1RB_1LF0RE_1LA1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23099011). vm_cast_no_check (eq_refl (Some true)). Qed.
