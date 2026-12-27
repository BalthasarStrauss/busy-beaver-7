(* BSIM7_10355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=397198798357634 ops=44117700 p=12 *)
Lemma bsim_10355_00 : halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_0LE1LD_1RA1LC_---0RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44117716). vm_cast_no_check (eq_refl (Some true)). Qed.
