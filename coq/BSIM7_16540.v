(* BSIM7_16540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34968378348 ops=22236364 p=12 *)
Lemma bsim_16540_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LC0LD_1RE1LD_1RA0RG_1RB0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22236380). vm_cast_no_check (eq_refl (Some true)). Qed.
