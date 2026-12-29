(* BSIM7_13145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44103477210612 ops=23732540 p=7 *)
Lemma bsim_13145_00 : halts (TM_from_str "1RB0RE_0LC0RA_---1LD_1LA1LG_0LF1LE_1RA1LD_1RA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23732556). vm_cast_no_check (eq_refl (Some true)). Qed.
