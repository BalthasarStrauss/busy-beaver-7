(* BSIM7_4216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124053198017 ops=27729045 p=12 *)
Lemma bsim_4216_00 : halts (TM_from_str "1RB1LC_1LA1RG_1LD1RC_1RE0LF_0LC0LD_1RA0RE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27729061). vm_cast_no_check (eq_refl (Some true)). Qed.
