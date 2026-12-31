(* BSIM7_15904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94061805785564 ops=27664419 p=12 *)
Lemma bsim_15904_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LD0LB_1RD1LA_1RD1RF_0RG1RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27664435). vm_cast_no_check (eq_refl (Some true)). Qed.
