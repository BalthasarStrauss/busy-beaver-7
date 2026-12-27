(* BSIM7_6984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18609682943493 ops=27811858 p=12 *)
Lemma bsim_6984_00 : halts (TM_from_str "1RB0LF_0RC1RA_1LD0RA_0RE---_1LA1RE_1LG0RG_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27811874). vm_cast_no_check (eq_refl (Some true)). Qed.
