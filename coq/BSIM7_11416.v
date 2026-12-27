(* BSIM7_11416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164389657902399 ops=47302263 p=9 *)
Lemma bsim_11416_00 : halts (TM_from_str "1RB1RD_1LC1RE_1RB1LD_1LB1LF_0RG1RB_0LC0RD_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47302279). vm_cast_no_check (eq_refl (Some true)). Qed.
