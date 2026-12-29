(* BSIM7_13718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66279238079125 ops=20525507 p=7 *)
Lemma bsim_13718_00 : halts (TM_from_str "1RB1LA_1RC1LC_1RD0LD_1LE1RF_0LA1LB_1RG---_0RE0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20525523). vm_cast_no_check (eq_refl (Some true)). Qed.
