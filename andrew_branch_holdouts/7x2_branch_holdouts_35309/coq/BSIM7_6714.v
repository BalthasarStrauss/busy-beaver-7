(* BSIM7_6714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10014852103 ops=184695214 p=12 *)
Lemma bsim_6714_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA0RC_1LE1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 184695230). vm_cast_no_check (eq_refl (Some true)). Qed.
