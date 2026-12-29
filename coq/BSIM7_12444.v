(* BSIM7_12444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34968388830 ops=22236364 p=12 *)
Lemma bsim_12444_00 : halts (TM_from_str "1RB0RC_1LC1RE_1LC0LD_1RE1LD_1RF0RG_0LF1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22236380). vm_cast_no_check (eq_refl (Some true)). Qed.
