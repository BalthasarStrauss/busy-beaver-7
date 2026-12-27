(* BSIM7_5377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31814524018164 ops=22937066 p=12 *)
Lemma bsim_5377_00 : halts (TM_from_str "1RB0LG_0LC0RD_1RE1LD_0LB0RE_0RF1RF_1LA0RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22937082). vm_cast_no_check (eq_refl (Some true)). Qed.
