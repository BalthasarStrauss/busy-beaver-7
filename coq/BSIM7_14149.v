(* BSIM7_14149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2321616916182 ops=22198716 p=12 *)
Lemma bsim_14149_00 : halts (TM_from_str "1RB1LC_1LA1RE_1LD1LG_1RE0LE_1LF0RB_---1LA_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22198732). vm_cast_no_check (eq_refl (Some true)). Qed.
