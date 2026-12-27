(* BSIM7_4100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2416334086761 ops=31610004 p=4 *)
Lemma bsim_4100_00 : halts (TM_from_str "1RB1LC_0LC---_1LE1LD_0RA0RF_1RD0LC_1RG1RF_1RE0RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31610020). vm_cast_no_check (eq_refl (Some true)). Qed.
