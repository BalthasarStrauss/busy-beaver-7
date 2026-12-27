(* BSIM7_10182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4034486205331 ops=39392641 p=12 *)
Lemma bsim_10182_00 : halts (TM_from_str "1RB1RG_0RC---_0RD0LC_1RE0LG_1RF0RD_1LD0RA_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39392657). vm_cast_no_check (eq_refl (Some true)). Qed.
