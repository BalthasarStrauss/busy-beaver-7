(* BSIM7_16705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12118041615708 ops=22844164 p=12 *)
Lemma bsim_16705_00 : halts (TM_from_str "1RB1RD_1RC---_0LA1LG_1RE1RG_0LF0RE_1RD1LF_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844180). vm_cast_no_check (eq_refl (Some true)). Qed.
