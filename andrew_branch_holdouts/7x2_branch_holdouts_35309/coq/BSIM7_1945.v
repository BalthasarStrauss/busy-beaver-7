(* BSIM7_1945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3164328510300 ops=7753298 p=12 *)
Lemma bsim_1945_00 : halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_1LF0RG_0RC1RF_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7753314). vm_cast_no_check (eq_refl (Some true)). Qed.
