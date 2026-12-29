(* BSIM7_14624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538153316781 ops=25515184 p=12 *)
Lemma bsim_14624_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LD_1LE0RD_1LF0LB_1LA0LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25515200). vm_cast_no_check (eq_refl (Some true)). Qed.
