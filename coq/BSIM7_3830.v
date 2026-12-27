(* BSIM7_3830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77525332148884 ops=26685606 p=12 *)
Lemma bsim_3830_00 : halts (TM_from_str "1RB1RE_1LC1RG_0RA1LD_1RA0LD_1RC0RF_1RD0RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26685622). vm_cast_no_check (eq_refl (Some true)). Qed.
