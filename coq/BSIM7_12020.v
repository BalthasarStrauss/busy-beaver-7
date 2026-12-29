(* BSIM7_12020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46352122422289 ops=31210430 p=12 *)
Lemma bsim_12020_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_0LE0LA_1LC0LB_1RF0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31210446). vm_cast_no_check (eq_refl (Some true)). Qed.
