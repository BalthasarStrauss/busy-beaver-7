(* BSIM7_10629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28028528422532 ops=31338412 p=12 *)
Lemma bsim_10629_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LA0LD_1RE0LB_0RE1RF_0RB0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31338428). vm_cast_no_check (eq_refl (Some true)). Qed.
