(* BSIM7_8165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130771458649192 ops=37457809 p=12 *)
Lemma bsim_8165_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1LE_0LC0LE_0RG---_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37457825). vm_cast_no_check (eq_refl (Some true)). Qed.
