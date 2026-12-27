(* BSIM7_7614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6091349496398 ops=25968748 p=12 *)
Lemma bsim_7614_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LF0LE_1LB1LG_1RA1LD_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25968764). vm_cast_no_check (eq_refl (Some true)). Qed.
