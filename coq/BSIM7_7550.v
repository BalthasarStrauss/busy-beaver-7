(* BSIM7_7550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648629791185 ops=24253271 p=12 *)
Lemma bsim_7550_00 : halts (TM_from_str "1RB0LA_0RC1RG_1LD0RF_0LD0LE_1LF1LA_1RB1RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24253287). vm_cast_no_check (eq_refl (Some true)). Qed.
