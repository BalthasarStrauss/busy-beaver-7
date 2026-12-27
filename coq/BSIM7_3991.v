(* BSIM7_3991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=229884123973 ops=32468116 p=12 *)
Lemma bsim_3991_00 : halts (TM_from_str "1RB0RF_1RC0RE_0RD0RA_1LA1RG_1LD0LA_1RA1LE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32468132). vm_cast_no_check (eq_refl (Some true)). Qed.
