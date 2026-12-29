(* BSIM7_12687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22903526019100 ops=28832629 p=12 *)
Lemma bsim_12687_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LD1RD_1LE0RB_0LF0LB_1RA0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28832645). vm_cast_no_check (eq_refl (Some true)). Qed.
