(* BSIM7_10646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49956954359711 ops=33681215 p=12 *)
Lemma bsim_10646_00 : halts (TM_from_str "1RB0LB_1RC0RD_1RD1LG_1LE1RG_0LA0LF_---0RD_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.
