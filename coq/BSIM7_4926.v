(* BSIM7_4926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76710399644130 ops=27546866 p=12 *)
Lemma bsim_4926_00 : halts (TM_from_str "1RB1LE_1RC1RA_1RD0RB_0LE0RG_1LF0LA_---0LC_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27546882). vm_cast_no_check (eq_refl (Some true)). Qed.
