(* BSIM7_8401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=202899186249037 ops=39523167 p=12 *)
Lemma bsim_8401_00 : halts (TM_from_str "1RB0LA_0RC1RE_0LD1RA_1LA1LA_0RF1RG_1LC0RB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39523183). vm_cast_no_check (eq_refl (Some true)). Qed.
