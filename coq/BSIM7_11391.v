(* BSIM7_11391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130312274065505 ops=47223930 p=12 *)
Lemma bsim_11391_00 : halts (TM_from_str "1RB---_0LC0RD_0RD1LB_1RE0LG_1LC0RF_1RD1RA_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47223946). vm_cast_no_check (eq_refl (Some true)). Qed.
