(* BSIM7_5580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45062996294849 ops=26857356 p=12 *)
Lemma bsim_5580_00 : halts (TM_from_str "1RB0RF_1LC1LB_1LE0LD_0RD0LB_1RA1LC_---0RG_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26857372). vm_cast_no_check (eq_refl (Some true)). Qed.
