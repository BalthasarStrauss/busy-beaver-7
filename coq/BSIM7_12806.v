(* BSIM7_12806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53148186694032 ops=24844891 p=12 *)
Lemma bsim_12806_00 : halts (TM_from_str "1RB0LD_1RC---_1LD0RE_0LA0LE_0LA0RF_0LG0RG_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24844907). vm_cast_no_check (eq_refl (Some true)). Qed.
