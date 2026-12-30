(* BSIM7_819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840475168 ops=2143501111 p=12 *)
Lemma bsim_819_00 : halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF1RB_1RA0LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143501127). vm_cast_no_check (eq_refl (Some true)). Qed.
