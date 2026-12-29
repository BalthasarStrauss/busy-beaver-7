(* BSIM7_6771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12079402851 ops=198952847 p=12 *)
Lemma bsim_6771_00 : halts (TM_from_str "1RB1RA_1LC0RD_1RE1LD_1LB0RG_1LF0RE_1RA---_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 198952863). vm_cast_no_check (eq_refl (Some true)). Qed.
