(* BSIM7_8417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19404072441 ops=39669228 p=12 *)
Lemma bsim_8417_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD1LC_0RG0LA_1RF1RG_---1LD_1LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39669244). vm_cast_no_check (eq_refl (Some true)). Qed.
