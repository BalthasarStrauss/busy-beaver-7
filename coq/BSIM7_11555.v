(* BSIM7_11555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46770083245705 ops=29517234 p=12 *)
Lemma bsim_11555_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE1LG_0LA0RA_0RC1LC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29517250). vm_cast_no_check (eq_refl (Some true)). Qed.
