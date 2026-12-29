(* BSIM7_2227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26597448949 ops=11432039 p=12 *)
Lemma bsim_2227_00 : halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB---_1LF0RA_0LG0LA_1LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11432055). vm_cast_no_check (eq_refl (Some true)). Qed.
