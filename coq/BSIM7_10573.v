(* BSIM7_10573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13253113498607 ops=25117094 p=12 *)
Lemma bsim_10573_00 : halts (TM_from_str "1RB1RF_0LC0RC_0RE1LD_1LC0LD_0RA1RE_1RG1RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25117110). vm_cast_no_check (eq_refl (Some true)). Qed.
