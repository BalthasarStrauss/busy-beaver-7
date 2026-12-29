(* BSIM7_13350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22614895806 ops=25521645 p=12 *)
Lemma bsim_13350_00 : halts (TM_from_str "1RB0LE_1LC1RA_0RE1LD_0LC0LG_1RF1LA_0RA0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25521661). vm_cast_no_check (eq_refl (Some true)). Qed.
