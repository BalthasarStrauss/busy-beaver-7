(* BSIM7_6788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010306506098 ops=20926150 p=12 *)
Lemma bsim_6788_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE0LG_1LF0LC_1RE1LD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926166). vm_cast_no_check (eq_refl (Some true)). Qed.
