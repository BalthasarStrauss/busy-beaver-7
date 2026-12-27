(* BSIM7_6849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337018626754 ops=26969111 p=12 *)
Lemma bsim_6849_00 : halts (TM_from_str "1RB1LE_1LC1RG_---1RD_1LA0LE_1LF0LF_1LD0LC_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26969127). vm_cast_no_check (eq_refl (Some true)). Qed.
