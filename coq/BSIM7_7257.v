(* BSIM7_7257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92466828354 ops=24882514 p=10 *)
Lemma bsim_7257_00 : halts (TM_from_str "1RB1LG_1LC1RE_1RC0LD_1LA1LD_0LE0RF_1RA1LA_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
