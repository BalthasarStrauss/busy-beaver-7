(* BSIM7_6278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102370725505 ops=23620306 p=12 *)
Lemma bsim_6278_00 : halts (TM_from_str "1RB1RC_1LC0LG_1LF0LD_1LE1RE_0RA1LB_1RD0RE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620322). vm_cast_no_check (eq_refl (Some true)). Qed.
