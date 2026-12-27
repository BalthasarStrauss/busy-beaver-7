(* BSIM7_10408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130310319645894 ops=44427457 p=12 *)
Lemma bsim_10408_00 : halts (TM_from_str "1RB1LE_1LC0RF_0LD0LC_1RE1RA_0RD0LD_1RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44427473). vm_cast_no_check (eq_refl (Some true)). Qed.
