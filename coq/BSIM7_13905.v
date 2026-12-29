(* BSIM7_13905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45498634938 ops=22960985 p=12 *)
Lemma bsim_13905_00 : halts (TM_from_str "1RB0RD_1LC1RG_0LD1RA_1RC1RE_1LE0LF_1LD1LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22961001). vm_cast_no_check (eq_refl (Some true)). Qed.
