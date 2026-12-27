(* BSIM7_7969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325527926273 ops=35073438 p=12 *)
Lemma bsim_7969_00 : halts (TM_from_str "1RB1LG_1RC0LA_0RD0RB_1LE0RE_1LF1LB_1RF1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073454). vm_cast_no_check (eq_refl (Some true)). Qed.
