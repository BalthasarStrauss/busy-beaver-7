(* BSIM7_7714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12320680364 ops=474727099 p=12 *)
Lemma bsim_7714_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1RD_1LC1LE_0LD1LF_1RA1LG_1RG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 474727115). vm_cast_no_check (eq_refl (Some true)). Qed.
