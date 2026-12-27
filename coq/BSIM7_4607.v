(* BSIM7_4607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254029367075168 ops=31871414 p=12 *)
Lemma bsim_4607_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RE1LD_1LB0LC_1RA0LD_0RG1RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31871430). vm_cast_no_check (eq_refl (Some true)). Qed.
