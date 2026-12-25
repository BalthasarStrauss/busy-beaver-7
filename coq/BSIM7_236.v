(* BSIM7_236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22610367062 ops=99175800 p=12 *)
Lemma bsim_236_00 : halts (TM_from_str "1RB1LA_1RC0LE_1RD0LF_1LB1RG_0RA1LC_1LB1RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 99175816). vm_cast_no_check (eq_refl (Some true)). Qed.
