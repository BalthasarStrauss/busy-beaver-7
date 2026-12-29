(* BSIM7_12551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116759808897024 ops=35832253 p=9 *)
Lemma bsim_12551_00 : halts (TM_from_str "1RB1LD_1RC0RF_0RD1LG_0LE1LF_1LA0RE_0RB0LC_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35832269). vm_cast_no_check (eq_refl (Some true)). Qed.
