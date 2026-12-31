(* BSIM7_18709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=794768877555 ops=24337916 p=6 *)
Lemma bsim_18709_00 : halts (TM_from_str "1RB0LD_1RC1LA_1LB0RG_1LE0RG_0LF1RF_1RA0LB_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24337932). vm_cast_no_check (eq_refl (Some true)). Qed.
