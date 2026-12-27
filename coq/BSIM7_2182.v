(* BSIM7_2182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51870246632377 ops=30782391 p=12 *)
Lemma bsim_2182_00 : halts (TM_from_str "1RB1RE_1LC0RD_1LE0LD_1LC0RA_1RF0LD_1RA1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30782407). vm_cast_no_check (eq_refl (Some true)). Qed.
