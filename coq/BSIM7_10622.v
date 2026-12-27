(* BSIM7_10622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38307864176261 ops=30717072 p=12 *)
Lemma bsim_10622_00 : halts (TM_from_str "1RB---_1LC0RG_0LE0LD_0LC0LA_1LF0RB_1RB1LC_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30717088). vm_cast_no_check (eq_refl (Some true)). Qed.
