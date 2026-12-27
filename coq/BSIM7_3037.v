(* BSIM7_3037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132667121863063 ops=34347904 p=12 *)
Lemma bsim_3037_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA1LE_0LC1RD_0LA0RE_0RG---_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34347920). vm_cast_no_check (eq_refl (Some true)). Qed.
