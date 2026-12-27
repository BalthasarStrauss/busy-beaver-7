(* BSIM7_10341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=654397831797144 ops=44061623 p=12 *)
Lemma bsim_10341_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1RB0RE_0LF0LA_0LC---_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44061639). vm_cast_no_check (eq_refl (Some true)). Qed.
