(* BSIM7_2304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31323523624 ops=32149797 p=10 *)
Lemma bsim_2304_00 : halts (TM_from_str "1RB1LD_1LC1RB_1LD0LB_0RE0LA_---0RF_1RG1RD_1RA0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32149813). vm_cast_no_check (eq_refl (Some true)). Qed.
