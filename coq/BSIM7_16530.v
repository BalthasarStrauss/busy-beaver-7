(* BSIM7_16530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36683096266 ops=22159147 p=12 *)
Lemma bsim_16530_00 : halts (TM_from_str "1RB0RB_1LC1RE_1RG0LD_1RA1LD_1RF0LF_1RD1RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22159163). vm_cast_no_check (eq_refl (Some true)). Qed.
