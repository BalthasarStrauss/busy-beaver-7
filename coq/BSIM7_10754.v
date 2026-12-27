(* BSIM7_10754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=375300002503091 ops=45094246 p=12 *)
Lemma bsim_10754_00 : halts (TM_from_str "1RB1RE_1LC0RE_1LA0LD_0LB1LF_0RA1RA_0LB0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45094262). vm_cast_no_check (eq_refl (Some true)). Qed.
