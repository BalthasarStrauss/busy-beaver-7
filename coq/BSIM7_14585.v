(* BSIM7_14585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82720310322 ops=22379501 p=12 *)
Lemma bsim_14585_00 : halts (TM_from_str "1RB1RC_1LA1RA_0RA1LD_1LE0RE_---0LF_1LG1RC_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
