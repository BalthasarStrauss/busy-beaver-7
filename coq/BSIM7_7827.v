(* BSIM7_7827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=542448051537 ops=31827751 p=9 *)
Lemma bsim_7827_00 : halts (TM_from_str "1RB1LA_1RC0LB_1LD0RE_---1LE_0RG0RF_0RD1RA_0RA0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31827767). vm_cast_no_check (eq_refl (Some true)). Qed.
