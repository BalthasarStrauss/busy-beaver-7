(* BSIM7_1656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39926015257205 ops=23112252 p=12 *)
Lemma bsim_1656_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RD0RE_1RF0LB_1RA1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23112268). vm_cast_no_check (eq_refl (Some true)). Qed.
