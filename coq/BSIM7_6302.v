(* BSIM7_6302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34946430351 ops=26249950 p=12 *)
Lemma bsim_6302_00 : halts (TM_from_str "1RB1RG_1RC1RD_0LD0RB_---0LE_0LF1LE_0RB1LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26249966). vm_cast_no_check (eq_refl (Some true)). Qed.
