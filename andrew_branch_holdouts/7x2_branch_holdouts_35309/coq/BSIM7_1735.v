(* BSIM7_1735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2497752158 ops=4621900 p=6 *)
Lemma bsim_1735_00 : ~ halts (TM_from_str "1RB1LA_1RC0RF_0RD1RG_1LE1RE_0LA0LE_0RE1RE_0LC---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 4621916). vm_cast_no_check (eq_refl (Some false)). Qed.
