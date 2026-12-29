(* BSIM7_516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19206082870 ops=13955437 p=12 *)
Lemma bsim_516_00 : halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13955453). vm_cast_no_check (eq_refl (Some true)). Qed.
