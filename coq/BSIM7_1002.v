(* BSIM7_1002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128669941101887 ops=35888781 p=12 *)
Lemma bsim_1002_00 : halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---1LE_1LA0LF_1RB0LG_0LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
