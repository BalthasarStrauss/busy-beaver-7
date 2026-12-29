(* BSIM7_12742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15253092487756 ops=35948465 p=9 *)
Lemma bsim_12742_00 : halts (TM_from_str "1RB0RD_0LC---_0LD1LC_1RE1RF_0RF0LC_1LE1RG_0RA1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35948481). vm_cast_no_check (eq_refl (Some true)). Qed.
