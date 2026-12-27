(* BSIM7_2892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56177338114 ops=36169185 p=5 *)
Lemma bsim_2892_00 : halts (TM_from_str "1RB0RG_1LC0LD_1RE1LD_1LB0RF_1RF0RE_0RA0LB_---0RE") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 36169201). vm_cast_no_check (eq_refl (Some true)). Qed.
