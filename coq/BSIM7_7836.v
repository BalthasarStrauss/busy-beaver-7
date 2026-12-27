(* BSIM7_7836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179847467672 ops=32101859 p=12 *)
Lemma bsim_7836_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LA---_0LA0RE_1LF0RF_1LG0RB_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32101875). vm_cast_no_check (eq_refl (Some true)). Qed.
