(* BSIM7_4545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18009260704019 ops=23869919 p=9 *)
Lemma bsim_4545_00 : halts (TM_from_str "1RB0LD_0RC0RA_1RD1RG_1LE1RC_0LF0LE_1LB0LC_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23869935). vm_cast_no_check (eq_refl (Some true)). Qed.
