(* BSIM7_13793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80909695793995 ops=21871840 p=12 *)
Lemma bsim_13793_00 : halts (TM_from_str "1RB0LF_0RC1RD_0RD0LE_1LE1RE_0RA0LC_1LA1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21871856). vm_cast_no_check (eq_refl (Some true)). Qed.
