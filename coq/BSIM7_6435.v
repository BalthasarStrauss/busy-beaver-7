(* BSIM7_6435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4774843258981 ops=27435165 p=4 *)
Lemma bsim_6435_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0RD0LB_1RB1RF_0RB0RD_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27435181). vm_cast_no_check (eq_refl (Some true)). Qed.
