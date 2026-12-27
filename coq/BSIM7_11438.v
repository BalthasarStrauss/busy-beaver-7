(* BSIM7_11438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156375042985948 ops=47379631 p=12 *)
Lemma bsim_11438_00 : halts (TM_from_str "1RB0LF_1LC1RF_0LD1LC_0LE0LC_1LA0RG_0RA0LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47379647). vm_cast_no_check (eq_refl (Some true)). Qed.
