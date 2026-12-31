(* BSIM7_17965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56289779070 ops=20122295 p=12 *)
Lemma bsim_17965_00 : halts (TM_from_str "1RB0LE_1LC1RB_1RE1RD_1LE0RC_1LA1RF_1LF1LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122311). vm_cast_no_check (eq_refl (Some true)). Qed.
