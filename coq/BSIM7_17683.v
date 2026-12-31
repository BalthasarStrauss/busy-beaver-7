(* BSIM7_17683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123283201743 ops=24882666 p=10 *)
Lemma bsim_17683_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LB1RB_1RE1RD_1LA1RG_1LE1RE_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882682). vm_cast_no_check (eq_refl (Some true)). Qed.
