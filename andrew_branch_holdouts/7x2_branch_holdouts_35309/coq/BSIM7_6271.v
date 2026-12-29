(* BSIM7_6271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123182741764238 ops=106958682 p=12 *)
Lemma bsim_6271_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA0RF_0RG---_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 106958698). vm_cast_no_check (eq_refl (Some true)). Qed.
