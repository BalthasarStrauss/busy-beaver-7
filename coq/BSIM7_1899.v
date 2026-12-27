(* BSIM7_1899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76299269992369 ops=27457834 p=12 *)
Lemma bsim_1899_00 : halts (TM_from_str "1RB0LA_1LC1RD_1LA1RB_1RE0RF_0RB0RA_1RG1RE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27457850). vm_cast_no_check (eq_refl (Some true)). Qed.
