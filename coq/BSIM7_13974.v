(* BSIM7_13974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17467468359039 ops=22382626 p=9 *)
Lemma bsim_13974_00 : halts (TM_from_str "1RB0RA_1LC0RC_1RA1RD_1RG1LE_0LA0LF_0LD0LF_0RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22382642). vm_cast_no_check (eq_refl (Some true)). Qed.
