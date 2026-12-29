(* BSIM7_2666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11896375053 ops=19210938 p=10 *)
Lemma bsim_2666_00 : halts (TM_from_str "1RB0LF_1LC1RA_---0LD_0RE0LG_0RF1RD_1LA1RE_1RC0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 19210954). vm_cast_no_check (eq_refl (Some true)). Qed.
