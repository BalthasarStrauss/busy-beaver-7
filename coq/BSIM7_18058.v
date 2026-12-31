(* BSIM7_18058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24314678571710 ops=21407856 p=9 *)
Lemma bsim_18058_00 : halts (TM_from_str "1RB0LB_1LC1LF_---1LD_0LE1LG_1RA1RE_0LG0RE_1LC0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21407872). vm_cast_no_check (eq_refl (Some true)). Qed.
