(* BSIM7_14021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22568805131 ops=23480544 p=12 *)
Lemma bsim_14021_00 : halts (TM_from_str "1RB0LA_1RC0RC_1LD0RF_1LA1LE_---0LD_1RG0RA_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23480560). vm_cast_no_check (eq_refl (Some true)). Qed.
