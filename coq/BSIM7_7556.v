(* BSIM7_7556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54975686249330 ops=24330309 p=12 *)
Lemma bsim_7556_00 : halts (TM_from_str "1RB---_0RC0LD_1LD0LG_1RE0LC_0RF0RD_1RG0LA_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24330325). vm_cast_no_check (eq_refl (Some true)). Qed.
