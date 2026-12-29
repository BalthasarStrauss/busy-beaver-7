(* BSIM7_2908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36097872833 ops=26147761 p=12 *)
Lemma bsim_2908_00 : halts (TM_from_str "1RB1RA_1LC1RE_0LF1RD_---1LB_1LG0RB_1LD0LE_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
