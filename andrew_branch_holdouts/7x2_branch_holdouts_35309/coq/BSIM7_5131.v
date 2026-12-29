(* BSIM7_5131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=527518139515222 ops=78822120 p=12 *)
Lemma bsim_5131_00 : halts (TM_from_str "1RB1RG_1RC0LE_1LD0LA_1RD1RE_---1LF_1LG0LF_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78822136). vm_cast_no_check (eq_refl (Some true)). Qed.
