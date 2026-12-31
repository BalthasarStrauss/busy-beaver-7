(* BSIM7_17037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18992163407117 ops=23573469 p=4 *)
Lemma bsim_17037_00 : halts (TM_from_str "1RB---_0RC1RF_1LD0RG_0LE1LD_1RA0LD_1LD0RE_0RD0LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23573485). vm_cast_no_check (eq_refl (Some true)). Qed.
