(* BSIM7_10724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16550797791191 ops=44910866 p=7 *)
Lemma bsim_10724_00 : halts (TM_from_str "1RB1LA_0LA1RC_1RA1RD_1LD0RE_0RF1LB_---1RG_0RB1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44910882). vm_cast_no_check (eq_refl (Some true)). Qed.
