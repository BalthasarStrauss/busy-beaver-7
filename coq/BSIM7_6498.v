(* BSIM7_6498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5983048712426 ops=21927642 p=8 *)
Lemma bsim_6498_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RG1RD_0LE1LD_0RA1LD_1RC0RB_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21927658). vm_cast_no_check (eq_refl (Some true)). Qed.
