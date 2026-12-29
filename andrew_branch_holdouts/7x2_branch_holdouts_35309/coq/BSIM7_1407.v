(* BSIM7_1407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367657000945 ops=2392278 p=12 *)
Lemma bsim_1407_00 : halts (TM_from_str "1RB0RG_1LC0LE_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392294). vm_cast_no_check (eq_refl (Some true)). Qed.
