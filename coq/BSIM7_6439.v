(* BSIM7_6439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28458522758175 ops=28084012 p=7 *)
Lemma bsim_6439_00 : halts (TM_from_str "1RB0RE_0LC1LB_0LA1LD_1LE1LF_1RA1RE_1LG0RB_---1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28084028). vm_cast_no_check (eq_refl (Some true)). Qed.
