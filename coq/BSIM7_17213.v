(* BSIM7_17213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31514663366824 ops=24127919 p=12 *)
Lemma bsim_17213_00 : halts (TM_from_str "1RB---_0RC1RG_0LD0LE_1RE1LF_1LF1RG_1RC0LF_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24127935). vm_cast_no_check (eq_refl (Some true)). Qed.
