(* BSIM7_11791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225826895863 ops=23987170 p=8 *)
Lemma bsim_11791_00 : halts (TM_from_str "1RB1RG_1RC0RB_1LD1RA_0LE0LD_1RE1LF_1RE0RC_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23987186). vm_cast_no_check (eq_refl (Some true)). Qed.
