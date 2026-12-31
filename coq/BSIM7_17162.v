(* BSIM7_17162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2368126301250 ops=23847431 p=12 *)
Lemma bsim_17162_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LE1RA_1LA1LF_1LD1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23847447). vm_cast_no_check (eq_refl (Some true)). Qed.
