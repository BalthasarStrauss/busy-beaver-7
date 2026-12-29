(* BSIM7_13401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166183350293767 ops=31851256 p=7 *)
Lemma bsim_13401_00 : halts (TM_from_str "1RB1RE_0RC1RD_0LD0RA_0LA0RD_1LF0RG_1RA0LF_1RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31851272). vm_cast_no_check (eq_refl (Some true)). Qed.
