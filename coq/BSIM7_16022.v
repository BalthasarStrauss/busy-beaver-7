(* BSIM7_16022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41162533687912 ops=26690808 p=12 *)
Lemma bsim_16022_00 : halts (TM_from_str "1RB1LA_1LC0RB_0LD0RA_1RD1LE_1LF0LG_0LC---_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26690824). vm_cast_no_check (eq_refl (Some true)). Qed.
