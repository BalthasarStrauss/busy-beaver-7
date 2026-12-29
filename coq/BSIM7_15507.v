(* BSIM7_15507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92284197163 ops=26595142 p=12 *)
Lemma bsim_15507_00 : halts (TM_from_str "1RB1RA_1LC0RG_1RD0LD_0LE0LF_1RE0RA_0RF1LB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26595158). vm_cast_no_check (eq_refl (Some true)). Qed.
