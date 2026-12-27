(* BSIM7_5994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74680295645 ops=32413185 p=12 *)
Lemma bsim_5994_00 : halts (TM_from_str "1RB1RD_0RC0RC_1LD1RC_1LE1LF_1RA0LA_1LG0LE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413201). vm_cast_no_check (eq_refl (Some true)). Qed.
