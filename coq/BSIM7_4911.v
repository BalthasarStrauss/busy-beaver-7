(* BSIM7_4911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91089640193 ops=25655325 p=12 *)
Lemma bsim_4911_00 : halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_0LE1LF_0RA1LE_1LC0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25655341). vm_cast_no_check (eq_refl (Some true)). Qed.
