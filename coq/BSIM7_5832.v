(* BSIM7_5832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9152827697668 ops=34153956 p=12 *)
Lemma bsim_5832_00 : halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_0RB0LF_1RA0RF_1RE0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34153972). vm_cast_no_check (eq_refl (Some true)). Qed.
