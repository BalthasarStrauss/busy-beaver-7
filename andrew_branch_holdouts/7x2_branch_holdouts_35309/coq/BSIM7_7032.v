(* BSIM7_7032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1037763941744 ops=246265554 p=6 *)
Lemma bsim_7032_00 : halts (TM_from_str "1RB0RD_1RC0LB_1LD1RA_0RE1LB_1LA0RF_0RD1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 246265570). vm_cast_no_check (eq_refl (Some true)). Qed.
