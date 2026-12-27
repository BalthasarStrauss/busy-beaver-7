(* BSIM7_10016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429281760337 ops=43740792 p=12 *)
Lemma bsim_10016_00 : halts (TM_from_str "1RB0LA_0RC0RB_1LD0LF_1LE0RF_1LF1LD_0RA0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
