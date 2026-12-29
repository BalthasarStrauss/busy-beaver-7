(* BSIM7_14948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19318481868774 ops=22199136 p=12 *)
Lemma bsim_14948_00 : halts (TM_from_str "1RB1LD_1RC0LG_1RD1RF_1RE1RC_1LF---_1RA0RB_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22199152). vm_cast_no_check (eq_refl (Some true)). Qed.
