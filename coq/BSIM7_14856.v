(* BSIM7_14856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5909079909449 ops=22130564 p=9 *)
Lemma bsim_14856_00 : halts (TM_from_str "1RB1LB_1RC1RG_1LD1RD_0RE1LE_0RA0LF_1LE0LF_0RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22130580). vm_cast_no_check (eq_refl (Some true)). Qed.
