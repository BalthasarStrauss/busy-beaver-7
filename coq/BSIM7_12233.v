(* BSIM7_12233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156915563239130 ops=39562365 p=8 *)
Lemma bsim_12233_00 : halts (TM_from_str "1RB1LF_0RC0RA_1LD1RB_0LE0RC_1LA0LC_1LD0LG_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39562381). vm_cast_no_check (eq_refl (Some true)). Qed.
