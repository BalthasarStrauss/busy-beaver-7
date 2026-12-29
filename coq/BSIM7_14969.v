(* BSIM7_14969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123145365238997 ops=24371129 p=10 *)
Lemma bsim_14969_00 : halts (TM_from_str "1RB0RF_1LC0LG_1RE1LD_1LB---_0RA0RF_1RG1RE_1LA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24371145). vm_cast_no_check (eq_refl (Some true)). Qed.
