(* BSIM7_1911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4788500160786 ops=7651634 p=12 *)
Lemma bsim_1911_00 : halts (TM_from_str "1RB0RA_1LC1LG_1RE0LD_0LE1LF_0RF0RA_1LB---_0LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7651650). vm_cast_no_check (eq_refl (Some true)). Qed.
