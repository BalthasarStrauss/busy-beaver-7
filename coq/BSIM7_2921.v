(* BSIM7_2921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43389150716 ops=21079925 p=12 *)
Lemma bsim_2921_00 : halts (TM_from_str "1RB0LG_1RC0LF_1LD0RE_1LA0RC_1LE1LB_1RD1LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21079941). vm_cast_no_check (eq_refl (Some true)). Qed.
