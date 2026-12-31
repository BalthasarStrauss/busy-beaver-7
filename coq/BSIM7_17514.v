(* BSIM7_17514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50619851601444 ops=24646790 p=12 *)
Lemma bsim_17514_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1LA1RE_0LA---_1RG0RB_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24646806). vm_cast_no_check (eq_refl (Some true)). Qed.
