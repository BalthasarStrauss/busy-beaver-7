(* BSIM7_12408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68530945026658 ops=40152943 p=12 *)
Lemma bsim_12408_00 : halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_1LA0RE_1LA0LE_0RC1RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40152959). vm_cast_no_check (eq_refl (Some true)). Qed.
