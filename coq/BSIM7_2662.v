(* BSIM7_2662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141128244305636 ops=34814131 p=11 *)
Lemma bsim_2662_00 : halts (TM_from_str "1RB1RE_1RC1LF_1RD0LC_1RE0RE_1LF0RG_---1LC_0LD1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34814147). vm_cast_no_check (eq_refl (Some true)). Qed.
