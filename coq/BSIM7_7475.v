(* BSIM7_7475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6266148729918 ops=22935992 p=6 *)
Lemma bsim_7475_00 : halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_1RE0LE_1LA0LE_0LE1LF_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22936008). vm_cast_no_check (eq_refl (Some true)). Qed.
