(* BSIM7_4357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724210961 ops=48019556 p=12 *)
Lemma bsim_4357_00 : halts (TM_from_str "1RB1RF_1LC1RE_---1LD_1RE1LC_0RG0LF_1RA1LE_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019572). vm_cast_no_check (eq_refl (Some true)). Qed.
