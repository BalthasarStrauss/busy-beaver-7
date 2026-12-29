(* BSIM7_12414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737672914909 ops=40370458 p=12 *)
Lemma bsim_12414_00 : halts (TM_from_str "1RB---_0RC1RB_1LD1RG_1RD1LE_0LF0LD_1RA0LC_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40370474). vm_cast_no_check (eq_refl (Some true)). Qed.
