(* BSIM7_16206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82385882676 ops=20857864 p=12 *)
Lemma bsim_16206_00 : halts (TM_from_str "1RB0LF_1LC1RA_0LD0RD_1LA1RE_1LE0LB_0LG0RC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20857880). vm_cast_no_check (eq_refl (Some true)). Qed.
