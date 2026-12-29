(* BSIM7_14726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105868522669636 ops=25754809 p=12 *)
Lemma bsim_14726_00 : halts (TM_from_str "1RB1RD_1LC1RD_1LA0LC_0RE1RB_1RC0RF_1RE1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25754825). vm_cast_no_check (eq_refl (Some true)). Qed.
