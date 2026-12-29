(* BSIM7_15278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255230094635085 ops=26366964 p=10 *)
Lemma bsim_15278_00 : halts (TM_from_str "1RB0LC_0LA0RF_0RD0LG_1LE---_1LA1RB_1LB0RE_1LE0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26366980). vm_cast_no_check (eq_refl (Some true)). Qed.
