(* BSIM7_12128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54136966425 ops=26149832 p=12 *)
Lemma bsim_12128_00 : halts (TM_from_str "1RB1LD_0LC1RF_1RA1LC_1RE1LE_0RB1RG_---0RD_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26149848). vm_cast_no_check (eq_refl (Some true)). Qed.
