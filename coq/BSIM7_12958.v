(* BSIM7_12958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=468863043235 ops=21133320 p=8 *)
Lemma bsim_12958_00 : halts (TM_from_str "1RB0RD_1RC1RG_0LD0RA_1LF0RE_1LD0LC_0RG1LE_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21133336). vm_cast_no_check (eq_refl (Some true)). Qed.
