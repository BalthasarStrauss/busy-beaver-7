(* BSIM7_10463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27789058527 ops=44611309 p=12 *)
Lemma bsim_10463_00 : halts (TM_from_str "1RB---_0RC1RG_1RD1LF_0LE0RG_0RA0LF_1LC0LD_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44611325). vm_cast_no_check (eq_refl (Some true)). Qed.
