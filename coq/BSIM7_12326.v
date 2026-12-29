(* BSIM7_12326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147525730992151 ops=28542772 p=12 *)
Lemma bsim_12326_00 : halts (TM_from_str "1RB1LC_1LC0LD_0RD0LB_1LF1RE_1LF0RA_---1LG_1RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28542788). vm_cast_no_check (eq_refl (Some true)). Qed.
