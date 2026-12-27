(* BSIM7_2180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99070033766409 ops=30737861 p=10 *)
Lemma bsim_2180_00 : halts (TM_from_str "1RB---_1RC0RD_1LD0LC_1RE0LC_1RF1RE_0LG1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30737877). vm_cast_no_check (eq_refl (Some true)). Qed.
