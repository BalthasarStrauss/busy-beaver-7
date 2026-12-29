(* BSIM7_12731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99590719585771 ops=34342108 p=7 *)
Lemma bsim_12731_00 : halts (TM_from_str "1RB1LD_1LC0RF_1RE0RA_1LE---_0LC1RG_0RE1RA_1RB0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
