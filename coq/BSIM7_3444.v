(* BSIM7_3444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115156359009656 ops=39219827 p=12 *)
Lemma bsim_3444_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD---_1LA0RB_0LF0LC_0LG0RD_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39219843). vm_cast_no_check (eq_refl (Some true)). Qed.
