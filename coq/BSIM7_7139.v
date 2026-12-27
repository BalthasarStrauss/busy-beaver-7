(* BSIM7_7139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61092675504796 ops=26476696 p=12 *)
Lemma bsim_7139_00 : halts (TM_from_str "1RB1LA_1RC1RG_0RD---_0RE1LA_0RF0LF_1LF0LD_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26476712). vm_cast_no_check (eq_refl (Some true)). Qed.
