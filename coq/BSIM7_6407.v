(* BSIM7_6407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25162940925368 ops=23648662 p=12 *)
Lemma bsim_6407_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RC_1LE1LC_---0LF_1LG0LF_0LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23648678). vm_cast_no_check (eq_refl (Some true)). Qed.
