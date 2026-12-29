(* BSIM7_11600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475144484486 ops=36313522 p=10 *)
Lemma bsim_11600_00 : halts (TM_from_str "1RB0RF_1LC1RG_1LD0LB_1RE1LG_1LA1RE_1LB1RA_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313538). vm_cast_no_check (eq_refl (Some true)). Qed.
