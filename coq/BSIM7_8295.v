(* BSIM7_8295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305177027943853 ops=38988290 p=12 *)
Lemma bsim_8295_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD1RC_0RE1LF_0LF0RB_1LA1RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38988306). vm_cast_no_check (eq_refl (Some true)). Qed.
