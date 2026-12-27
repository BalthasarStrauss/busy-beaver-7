(* BSIM7_3604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25059002449118 ops=39190859 p=12 *)
Lemma bsim_3604_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RB0RE_1RE0RA_1LE0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39190875). vm_cast_no_check (eq_refl (Some true)). Qed.
