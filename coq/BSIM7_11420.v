(* BSIM7_11420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20170657891734 ops=47304930 p=12 *)
Lemma bsim_11420_00 : halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_1LB1LA_0RG1RA_0LA0RB_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47304946). vm_cast_no_check (eq_refl (Some true)). Qed.
