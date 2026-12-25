(* BSIM7_1143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=413427711203 ops=21948220 p=10 *)
Lemma bsim_1143_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_1LA0RC_0LA1RD_1RA0LD_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21948236). vm_cast_no_check (eq_refl (Some true)). Qed.
