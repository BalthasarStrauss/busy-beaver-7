(* BSIM7_6073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99873460974098 ops=37573431 p=9 *)
Lemma bsim_6073_00 : halts (TM_from_str "1RB0RC_1LA1RG_1LD1RD_1LE0RA_0LF1LF_0LA0LC_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37573447). vm_cast_no_check (eq_refl (Some true)). Qed.
