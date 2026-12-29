(* BSIM7_12482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93669422390031 ops=26795223 p=12 *)
Lemma bsim_12482_00 : halts (TM_from_str "1RB1RD_1LC---_1RF0LD_1LE1RG_1LC1LE_0RA1RG_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26795239). vm_cast_no_check (eq_refl (Some true)). Qed.
