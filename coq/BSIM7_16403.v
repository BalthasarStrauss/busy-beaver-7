(* BSIM7_16403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16143487020866 ops=21650996 p=12 *)
Lemma bsim_16403_00 : halts (TM_from_str "1RB0RG_0RC1RC_1LD0LA_1RB0RE_0RA1LF_0LE0LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21651012). vm_cast_no_check (eq_refl (Some true)). Qed.
