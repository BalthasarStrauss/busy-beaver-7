(* BSIM7_9298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7098930598341 ops=41709927 p=6 *)
Lemma bsim_9298_00 : halts (TM_from_str "1RB0RE_0RC1RD_1RD---_1LE1LD_1RF0LD_0RG1RF_1RA1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41709943). vm_cast_no_check (eq_refl (Some true)). Qed.
