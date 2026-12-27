(* BSIM7_7307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66913590895 ops=31833255 p=12 *)
Lemma bsim_7307_00 : halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1LE0LE_0RA1LF_1LC0LG_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31833271). vm_cast_no_check (eq_refl (Some true)). Qed.
