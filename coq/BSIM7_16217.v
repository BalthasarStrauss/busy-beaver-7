(* BSIM7_16217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86758329530444 ops=20937540 p=12 *)
Lemma bsim_16217_00 : halts (TM_from_str "1RB1RF_1RC1LD_1RD1RA_1LE0RC_1LC0LE_0RG---_0LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20937556). vm_cast_no_check (eq_refl (Some true)). Qed.
