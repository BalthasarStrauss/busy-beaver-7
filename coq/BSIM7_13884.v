(* BSIM7_13884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64049493268 ops=21594966 p=12 *)
Lemma bsim_13884_00 : halts (TM_from_str "1RB1LB_1LC0RE_1RF1LD_1LA1RG_---0LC_0RA1RD_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21594982). vm_cast_no_check (eq_refl (Some true)). Qed.
