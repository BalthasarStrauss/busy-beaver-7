(* BSIM7_18473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159649328269898 ops=23403488 p=8 *)
Lemma bsim_18473_00 : halts (TM_from_str "1RB1RF_1RC1RG_0LD0RF_1LF0RE_1LC1LE_1RA0LC_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23403504). vm_cast_no_check (eq_refl (Some true)). Qed.
