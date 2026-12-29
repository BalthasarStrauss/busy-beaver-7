(* BSIM7_1724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1042503020903 ops=4508216 p=12 *)
Lemma bsim_1724_00 : halts (TM_from_str "1RB1LG_1RC---_1RD0RG_1LE1RF_1LC0LE_1RG0RA_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4508232). vm_cast_no_check (eq_refl (Some true)). Qed.
