(* BSIM7_7755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11440783169 ops=474744258 p=12 *)
Lemma bsim_7755_00 : halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_---1LA_1RE0LF_0LG1LA_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 474744274). vm_cast_no_check (eq_refl (Some true)). Qed.
