(* BSIM7_3401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169125494708 ops=38961978 p=8 *)
Lemma bsim_3401_00 : halts (TM_from_str "1RB1RG_1LC1RB_---0LD_1LE0LF_1RE0RA_0LC0LE_1LC1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38961994). vm_cast_no_check (eq_refl (Some true)). Qed.
