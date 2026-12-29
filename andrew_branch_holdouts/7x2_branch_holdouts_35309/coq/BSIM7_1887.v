(* BSIM7_1887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574325273756 ops=7164507 p=12 *)
Lemma bsim_1887_00 : halts (TM_from_str "1RB0RD_1RC1LA_1LD0RA_0LE0LD_1RF1RB_1RG---_0LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7164523). vm_cast_no_check (eq_refl (Some true)). Qed.
