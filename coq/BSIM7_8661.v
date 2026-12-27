(* BSIM7_8661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63013516074957 ops=40309586 p=12 *)
Lemma bsim_8661_00 : halts (TM_from_str "1RB0LF_1LC0LA_1LD0LC_0LE0LA_1RA1RF_0RD1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40309602). vm_cast_no_check (eq_refl (Some true)). Qed.
