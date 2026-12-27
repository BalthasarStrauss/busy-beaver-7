(* BSIM7_2514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86396724427660 ops=34573944 p=12 *)
Lemma bsim_2514_00 : halts (TM_from_str "1RB1LG_0LC0LC_1LF0LD_0RE0RD_1LB0RC_1RD1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34573960). vm_cast_no_check (eq_refl (Some true)). Qed.
