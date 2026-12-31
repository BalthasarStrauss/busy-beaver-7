(* BSIM7_16129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368756763304 ops=20322167 p=10 *)
Lemma bsim_16129_00 : halts (TM_from_str "1RB0RG_1LC---_1LD0LB_1RE0LG_1RF0RF_0RA0RE_1LC1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
