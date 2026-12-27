(* BSIM7_3040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63417567327604 ops=34785895 p=12 *)
Lemma bsim_3040_00 : halts (TM_from_str "1RB1RE_0RC---_1RD1RB_0LA0LF_0RF0RD_1LG1RC_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34785911). vm_cast_no_check (eq_refl (Some true)). Qed.
