(* BSIM7_10667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=575333528823310 ops=37762823 p=12 *)
Lemma bsim_10667_00 : halts (TM_from_str "1RB1LG_1RC0RE_0LD0RF_1LE1LD_1LB0LA_---1RG_1RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37762839). vm_cast_no_check (eq_refl (Some true)). Qed.
