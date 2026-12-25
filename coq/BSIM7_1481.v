(* BSIM7_1481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44055427826230 ops=24020017 p=12 *)
Lemma bsim_1481_00 : halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1RE0RA_1LF0RD_0LB0LE_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24020033). vm_cast_no_check (eq_refl (Some true)). Qed.
