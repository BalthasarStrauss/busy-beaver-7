(* BSIM7_5986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310951477219 ops=30718269 p=12 *)
Lemma bsim_5986_00 : halts (TM_from_str "1RB0LE_0RC0RF_1RD0LA_1LA1RB_1LC0LE_1RG---_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718285). vm_cast_no_check (eq_refl (Some true)). Qed.
