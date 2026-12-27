(* BSIM7_6354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922061783165 ops=36176153 p=12 *)
Lemma bsim_6354_00 : halts (TM_from_str "1RB---_0RC1RB_1LD1RG_0LE1RA_1RD0LF_1LE0RC_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36176169). vm_cast_no_check (eq_refl (Some true)). Qed.
