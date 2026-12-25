(* BSIM7_1398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57947489483097 ops=20017893 p=12 *)
Lemma bsim_1398_00 : halts (TM_from_str "1RB---_1LC0LB_1RE1RD_1RE1LB_1RF0RD_0RG0RB_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20017909). vm_cast_no_check (eq_refl (Some true)). Qed.
