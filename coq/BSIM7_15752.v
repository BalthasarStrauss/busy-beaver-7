(* BSIM7_15752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142058710146614 ops=27401053 p=12 *)
Lemma bsim_15752_00 : halts (TM_from_str "1RB0LC_1LA1RC_0RD0LF_1LE0RA_1LA1RD_0LG1LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27401069). vm_cast_no_check (eq_refl (Some true)). Qed.
