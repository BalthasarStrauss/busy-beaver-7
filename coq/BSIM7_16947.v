(* BSIM7_16947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159649319042392 ops=23403488 p=8 *)
Lemma bsim_16947_00 : halts (TM_from_str "1RB1RF_0RC1RG_1LD1LC_0LE0RF_1LF0RC_1RA0LD_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23403504). vm_cast_no_check (eq_refl (Some true)). Qed.
