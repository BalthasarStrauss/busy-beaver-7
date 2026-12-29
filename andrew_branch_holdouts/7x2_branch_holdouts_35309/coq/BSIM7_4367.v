(* BSIM7_4367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746940605 ops=48032145 p=12 *)
Lemma bsim_4367_00 : halts (TM_from_str "1RB1RF_1LC1RG_---0LD_0LE0RB_1LF1LE_1RA1LG_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48032161). vm_cast_no_check (eq_refl (Some true)). Qed.
