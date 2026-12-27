(* BSIM7_3718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34797371194493 ops=27492053 p=10 *)
Lemma bsim_3718_00 : halts (TM_from_str "1RB1LA_0RC0RF_0RD---_1RE1LD_1LF1RF_0RD0LG_0LA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27492069). vm_cast_no_check (eq_refl (Some true)). Qed.
