(* BSIM7_028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 28) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12407485173 ops=14342857 p=6 *)
Lemma bsim_028_00 : halts (TM_from_str "1RB---_0LC1LA_1RD1LD_0RE0RD_1LF1RE_1LB0LG_0LD1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 14342873). vm_cast_no_check (eq_refl (Some true)). Qed.
