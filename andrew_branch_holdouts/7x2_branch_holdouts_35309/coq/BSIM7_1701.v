(* BSIM7_1701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2341316172392 ops=4179763 p=12 *)
Lemma bsim_1701_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_1RA1LB_0LG0RD_1RG1RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4179779). vm_cast_no_check (eq_refl (Some true)). Qed.
