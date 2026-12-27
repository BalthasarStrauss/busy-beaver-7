(* BSIM7_3686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82082343113059 ops=24903400 p=12 *)
Lemma bsim_3686_00 : halts (TM_from_str "1RB1LF_0RC1RF_1LC1RD_0RA0LE_1LD0LE_1RG---_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24903416). vm_cast_no_check (eq_refl (Some true)). Qed.
