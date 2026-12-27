(* BSIM7_4601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89559840505399 ops=31256860 p=12 *)
Lemma bsim_4601_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LE0LD_1LC1RB_0RD1LF_0LG---_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31256876). vm_cast_no_check (eq_refl (Some true)). Qed.
