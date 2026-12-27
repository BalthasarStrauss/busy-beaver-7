(* BSIM7_6807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27786151319722 ops=22832272 p=12 *)
Lemma bsim_6807_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD0RG_1RE0RE_1LA0LE_0RA0LB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22832288). vm_cast_no_check (eq_refl (Some true)). Qed.
