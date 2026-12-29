(* BSIM7_14339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117378889587742 ops=22393603 p=12 *)
Lemma bsim_14339_00 : halts (TM_from_str "1RB1LF_0RC1RE_0RD1RG_0LE0RA_1LA1RA_1RA0LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22393619). vm_cast_no_check (eq_refl (Some true)). Qed.
