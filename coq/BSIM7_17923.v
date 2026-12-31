(* BSIM7_17923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152030101256 ops=22979775 p=12 *)
Lemma bsim_17923_00 : halts (TM_from_str "1RB0LB_1RC1LA_0RD1RE_1LE1RF_1LF---_0RA0LG_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22979791). vm_cast_no_check (eq_refl (Some true)). Qed.
