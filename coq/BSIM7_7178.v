(* BSIM7_7178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=452025926556 ops=31855252 p=9 *)
Lemma bsim_7178_00 : halts (TM_from_str "1RB1RD_0LC0LD_1LA1RD_1LE1LG_---1LF_1RA0LB_1LF0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31855268). vm_cast_no_check (eq_refl (Some true)). Qed.
