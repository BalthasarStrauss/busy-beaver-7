(* BSIM7_1824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31052234479216 ops=26579687 p=12 *)
Lemma bsim_1824_00 : halts (TM_from_str "1RB0RE_0RC1RB_1RD1RF_1LE0LD_1RA0LD_0RA0RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26579703). vm_cast_no_check (eq_refl (Some true)). Qed.
