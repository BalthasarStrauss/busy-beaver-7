(* BSIM7_11513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99505345724790 ops=23471350 p=12 *)
Lemma bsim_11513_00 : halts (TM_from_str "1RB0RF_0RC1RE_1LD1RE_1LB0LE_1RA0LD_0RG---_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23471366). vm_cast_no_check (eq_refl (Some true)). Qed.
