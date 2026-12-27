(* BSIM7_10800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=622097745579009 ops=45340974 p=12 *)
Lemma bsim_10800_00 : halts (TM_from_str "1RB0RC_1LA1RG_1RD1RC_1LE1RE_1RB1LF_1RE0LF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45340990). vm_cast_no_check (eq_refl (Some true)). Qed.
