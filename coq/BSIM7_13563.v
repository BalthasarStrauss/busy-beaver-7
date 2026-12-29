(* BSIM7_13563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35924219523 ops=20310183 p=12 *)
Lemma bsim_13563_00 : halts (TM_from_str "1RB1LD_1RC1LF_1LA1RE_0LA0LB_0RG0RD_1RC1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20310199). vm_cast_no_check (eq_refl (Some true)). Qed.
