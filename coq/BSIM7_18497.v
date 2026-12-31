(* BSIM7_18497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34968395917 ops=22236364 p=12 *)
Lemma bsim_18497_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LC0LD_1RE1LD_1RA0RF_0LG0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22236380). vm_cast_no_check (eq_refl (Some true)). Qed.
