(* BSIM7_5829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120530884015531 ops=34003767 p=12 *)
Lemma bsim_5829_00 : halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE0LG_1LB---_1LA0RA_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34003783). vm_cast_no_check (eq_refl (Some true)). Qed.
