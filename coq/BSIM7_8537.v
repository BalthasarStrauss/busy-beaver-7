(* BSIM7_8537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44746562052 ops=22200962 p=12 *)
Lemma bsim_8537_00 : halts (TM_from_str "1RB0RD_1RC1LB_0RD0RA_1LE0LB_1LF0LF_1RG1LD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22200978). vm_cast_no_check (eq_refl (Some true)). Qed.
