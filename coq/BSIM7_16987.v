(* BSIM7_16987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57434310767 ops=21350422 p=12 *)
Lemma bsim_16987_00 : halts (TM_from_str "1RB0RD_1LC0RG_1RA1LD_1LE1LC_0LF---_0LC1LF_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21350438). vm_cast_no_check (eq_refl (Some true)). Qed.
