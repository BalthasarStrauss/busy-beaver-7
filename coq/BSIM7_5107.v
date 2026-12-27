(* BSIM7_5107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42737901576003 ops=23349262 p=12 *)
Lemma bsim_5107_00 : halts (TM_from_str "1RB0LF_0RC0LD_0RD1LF_1LE1RC_1LA1LG_0LC0LB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23349278). vm_cast_no_check (eq_refl (Some true)). Qed.
