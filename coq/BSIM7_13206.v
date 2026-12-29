(* BSIM7_13206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656199404557 ops=31518093 p=7 *)
Lemma bsim_13206_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_0LF1LE_1LA---_0RG1LC_0LE0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
