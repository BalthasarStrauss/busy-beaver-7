(* BSIM7_15990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38026386180533 ops=23270325 p=12 *)
Lemma bsim_15990_00 : halts (TM_from_str "1RB---_0RC1RB_1LD0LG_1LE0RB_0LA0LF_1LC1RD_0RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23270341). vm_cast_no_check (eq_refl (Some true)). Qed.
