(* BSIM7_1646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105549811182839 ops=22281665 p=12 *)
Lemma bsim_1646_00 : halts (TM_from_str "1RB0RE_0RC1RD_1LD1RC_0LE0RB_1RG1RF_1LG---_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22281681). vm_cast_no_check (eq_refl (Some true)). Qed.
