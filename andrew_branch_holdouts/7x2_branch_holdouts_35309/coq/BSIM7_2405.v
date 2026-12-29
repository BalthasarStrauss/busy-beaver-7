(* BSIM7_2405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16891804829 ops=16043615 p=6 *)
Lemma bsim_2405_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA0RG_1RA1RD_1LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 16043631). vm_cast_no_check (eq_refl (Some true)). Qed.
