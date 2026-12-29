(* BSIM7_11519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123145365238997 ops=24371129 p=10 *)
Lemma bsim_11519_00 : halts (TM_from_str "1RB0RE_1LC0LG_1RA1LD_1LB---_1RG1RF_0RA0RE_1LA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24371145). vm_cast_no_check (eq_refl (Some true)). Qed.
