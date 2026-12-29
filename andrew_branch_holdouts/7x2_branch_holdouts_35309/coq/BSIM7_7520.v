(* BSIM7_7520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14097843636509583 ops=378946192 p=12 *)
Lemma bsim_7520_00 : halts (TM_from_str "1RB0RE_1RC0LF_1LD0LA_1LE0LD_1RA1RG_---1LC_0RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946208). vm_cast_no_check (eq_refl (Some true)). Qed.
