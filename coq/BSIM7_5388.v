(* BSIM7_5388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36388071798285 ops=24772101 p=12 *)
Lemma bsim_5388_00 : halts (TM_from_str "1RB1LD_0RC---_1RD1RE_0LA1LD_1RF0RF_0RG0LC_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24772117). vm_cast_no_check (eq_refl (Some true)). Qed.
