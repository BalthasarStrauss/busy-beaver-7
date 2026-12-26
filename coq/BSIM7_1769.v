(* BSIM7_1769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69444016061 ops=26010809 p=12 *)
Lemma bsim_1769_00 : halts (TM_from_str "1RB0LA_0LC0RD_1LA1LB_1RE1RG_0LG1RF_1RB---_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26010825). vm_cast_no_check (eq_refl (Some true)). Qed.
