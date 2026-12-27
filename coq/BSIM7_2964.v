(* BSIM7_2964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33912161709 ops=24893815 p=12 *)
Lemma bsim_2964_00 : halts (TM_from_str "1RB0LE_1LC1RF_1RD1LC_0LC1RE_1RD1LA_1RG1RD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24893831). vm_cast_no_check (eq_refl (Some true)). Qed.
