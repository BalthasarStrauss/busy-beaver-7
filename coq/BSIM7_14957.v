(* BSIM7_14957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59897978096125 ops=23006119 p=12 *)
Lemma bsim_14957_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RE_1LA0LD_1RF0LB_0RA0RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006135). vm_cast_no_check (eq_refl (Some true)). Qed.
