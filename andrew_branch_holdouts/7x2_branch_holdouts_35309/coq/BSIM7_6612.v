(* BSIM7_6612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199028141504473 ops=140970036 p=12 *)
Lemma bsim_6612_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0RF_1RA0RG_0LG1RC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 140970052). vm_cast_no_check (eq_refl (Some true)). Qed.
