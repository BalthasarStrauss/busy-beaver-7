(* BSIM7_13294.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13294) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=279798655680 ops=20781386 p=9 *)
Lemma bsim_13294_00 : halts (TM_from_str "1RB0LF_0RC0RD_1RD0LD_1LE0LC_1LA0RE_0LG---_1LB0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20781402). vm_cast_no_check (eq_refl (Some true)). Qed.
