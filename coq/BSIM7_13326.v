(* BSIM7_13326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10885766641835 ops=23206597 p=12 *)
Lemma bsim_13326_00 : halts (TM_from_str "1RB---_0RC1RG_1LD0RF_1RE0LD_0RG1RF_1LD0RB_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23206613). vm_cast_no_check (eq_refl (Some true)). Qed.
