(* BSIM7_2105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14657350286 ops=8644971 p=7 *)
Lemma bsim_2105_00 : halts (TM_from_str "1RB---_1RC0RE_0RD0RF_1LE1LD_0LF0LD_0RB1RG_0LE1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 8644987). vm_cast_no_check (eq_refl (Some true)). Qed.
