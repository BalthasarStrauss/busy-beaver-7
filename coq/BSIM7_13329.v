(* BSIM7_13329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53891581123865 ops=23296669 p=12 *)
Lemma bsim_13329_00 : halts (TM_from_str "1RB1LC_0RC0RB_1LD1LA_1LE1LF_0RF0RA_0LD0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23296685). vm_cast_no_check (eq_refl (Some true)). Qed.
