(* BSIM7_6191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=625343492717552 ops=96134061 p=12 *)
Lemma bsim_6191_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LF1LA_0RE0RG_0RC0LG_1RC---_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96134077). vm_cast_no_check (eq_refl (Some true)). Qed.
