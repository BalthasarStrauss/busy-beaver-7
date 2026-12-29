(* BSIM7_12176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703563775164 ops=32465851 p=12 *)
Lemma bsim_12176_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_1LE---_0RA0LE_1RG0LC_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32465867). vm_cast_no_check (eq_refl (Some true)). Qed.
