(* BSIM7_17647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78485259099 ops=22664431 p=12 *)
Lemma bsim_17647_00 : halts (TM_from_str "1RB0RG_0RC---_0RD1RD_1LE1RD_1LF0LF_0LA1LG_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22664447). vm_cast_no_check (eq_refl (Some true)). Qed.
