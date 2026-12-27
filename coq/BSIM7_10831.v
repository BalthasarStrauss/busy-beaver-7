(* BSIM7_10831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20756897399984 ops=45522100 p=12 *)
Lemma bsim_10831_00 : halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_---0RC_1LF1LC_1LA0RG_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45522116). vm_cast_no_check (eq_refl (Some true)). Qed.
