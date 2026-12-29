(* BSIM7_13008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41024266779892 ops=26435199 p=12 *)
Lemma bsim_13008_00 : halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE0LD_1LG0RF_0LC---_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26435215). vm_cast_no_check (eq_refl (Some true)). Qed.
