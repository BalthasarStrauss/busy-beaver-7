(* BSIM7_13942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15251078053399 ops=23116583 p=12 *)
Lemma bsim_13942_00 : halts (TM_from_str "1RB0LD_1LC1RE_1RA1LB_1LA1LD_0RC1RF_1RG0RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23116599). vm_cast_no_check (eq_refl (Some true)). Qed.
