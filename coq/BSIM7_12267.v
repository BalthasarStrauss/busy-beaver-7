(* BSIM7_12267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215275354539186 ops=22923655 p=10 *)
Lemma bsim_12267_00 : halts (TM_from_str "1RB0RA_1LC0LF_---0LD_1LE0LG_1RA0LF_1LB1RE_0LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22923671). vm_cast_no_check (eq_refl (Some true)). Qed.
