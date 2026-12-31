(* BSIM7_16587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546087832613 ops=22329542 p=12 *)
Lemma bsim_16587_00 : halts (TM_from_str "1RB1RE_1RC0RC_1LD---_1RE1LD_1RA0RF_1RA0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22329558). vm_cast_no_check (eq_refl (Some true)). Qed.
