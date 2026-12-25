(* BSIM7_1023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475178039264 ops=38027312 p=12 *)
Lemma bsim_1023_00 : halts (TM_from_str "1RB0RG_1LC0LA_1LD0LB_1RE1RF_---1RF_1LA1RD_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38027328). vm_cast_no_check (eq_refl (Some true)). Qed.
