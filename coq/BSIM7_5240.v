(* BSIM7_5240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25862733325981 ops=26299039 p=12 *)
Lemma bsim_5240_00 : halts (TM_from_str "1RB1LE_1RC1RD_0RD1RB_1LA0RF_1LG1LF_1LA0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26299055). vm_cast_no_check (eq_refl (Some true)). Qed.
