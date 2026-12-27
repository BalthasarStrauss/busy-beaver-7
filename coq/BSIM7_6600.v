(* BSIM7_6600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124012408875 ops=34914879 p=12 *)
Lemma bsim_6600_00 : halts (TM_from_str "1RB1LF_1RC0RG_1RD1RA_1LE0LG_0LA1LE_---0LA_0RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34914895). vm_cast_no_check (eq_refl (Some true)). Qed.
