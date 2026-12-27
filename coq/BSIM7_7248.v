(* BSIM7_7248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301694703672 ops=24246701 p=12 *)
Lemma bsim_7248_00 : halts (TM_from_str "1RB0LF_0LC0LE_1RA1LD_0RE1RD_1RF0RC_1LA1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246717). vm_cast_no_check (eq_refl (Some true)). Qed.
