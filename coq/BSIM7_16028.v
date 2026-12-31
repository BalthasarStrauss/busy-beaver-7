(* BSIM7_16028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145410904590076 ops=27606292 p=9 *)
Lemma bsim_16028_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD1RE_0LE1LG_0LF0LC_0LG0RA_1LA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27606308). vm_cast_no_check (eq_refl (Some true)). Qed.
