(* BSIM7_6602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325516999421 ops=35073438 p=12 *)
Lemma bsim_6602_00 : halts (TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA0LC_---1LF_1LG1LB_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073454). vm_cast_no_check (eq_refl (Some true)). Qed.
