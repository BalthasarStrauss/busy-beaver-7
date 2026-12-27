(* BSIM7_6949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47966534423570 ops=22385629 p=12 *)
Lemma bsim_6949_00 : halts (TM_from_str "1RB0RD_1RC0RF_1LD0LA_1RA0LE_1LD0LE_0RE1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22385645). vm_cast_no_check (eq_refl (Some true)). Qed.
