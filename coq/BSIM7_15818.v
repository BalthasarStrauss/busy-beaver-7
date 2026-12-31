(* BSIM7_15818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4774843258981 ops=27435165 p=4 *)
Lemma bsim_15818_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE1LG_0RE0LB_0RB0RE_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27435181). vm_cast_no_check (eq_refl (Some true)). Qed.
