(* BSIM7_15220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21150759123168 ops=22743388 p=12 *)
Lemma bsim_15220_00 : halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_1LB0LA_0RF1LF_---0RA_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22743404). vm_cast_no_check (eq_refl (Some true)). Qed.
