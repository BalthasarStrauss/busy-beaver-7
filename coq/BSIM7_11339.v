(* BSIM7_11339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32370949510 ops=46929669 p=9 *)
Lemma bsim_11339_00 : halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_1RE1RF_1LB0RC_1RG1LA_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46929685). vm_cast_no_check (eq_refl (Some true)). Qed.
