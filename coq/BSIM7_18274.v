(* BSIM7_18274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176985090 ops=21075990 p=12 *)
Lemma bsim_18274_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0LA_1LC1LG_1RB0RF_1RC0RC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
