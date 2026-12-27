(* BSIM7_5588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64492563025177 ops=27265071 p=12 *)
Lemma bsim_5588_00 : halts (TM_from_str "1RB1RB_1LC0RE_1RE1LD_0LC0LA_1LF1RF_1RG0LB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27265087). vm_cast_no_check (eq_refl (Some true)). Qed.
