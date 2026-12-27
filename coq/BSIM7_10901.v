(* BSIM7_10901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163586226085001 ops=45932780 p=10 *)
Lemma bsim_10901_00 : halts (TM_from_str "1RB0LG_1RC0LA_1LD1RE_1LE1LB_1LF0RE_0RD0LC_---1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45932796). vm_cast_no_check (eq_refl (Some true)). Qed.
