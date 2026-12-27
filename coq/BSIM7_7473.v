(* BSIM7_7473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130357896541195 ops=22867747 p=12 *)
Lemma bsim_7473_00 : halts (TM_from_str "1RB0LF_0LC1RE_0LD1LB_1LA1LG_0RA0RE_1LC0LB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22867763). vm_cast_no_check (eq_refl (Some true)). Qed.
