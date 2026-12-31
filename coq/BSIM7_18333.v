(* BSIM7_18333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43650788584878 ops=22855280 p=8 *)
Lemma bsim_18333_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1RA1RG_0LF1RF_1RA0RD_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22855296). vm_cast_no_check (eq_refl (Some true)). Qed.
