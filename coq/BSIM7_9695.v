(* BSIM7_9695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193907383468824 ops=34423365 p=12 *)
Lemma bsim_9695_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD1RF_1LE0LG_1RB0LE_1LA0RE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34423381). vm_cast_no_check (eq_refl (Some true)). Qed.
