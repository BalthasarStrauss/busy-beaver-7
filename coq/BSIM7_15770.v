(* BSIM7_15770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176976369 ops=21075990 p=12 *)
Lemma bsim_15770_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_1LF0RC_1RG1RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
