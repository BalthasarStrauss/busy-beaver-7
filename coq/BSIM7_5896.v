(* BSIM7_5896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=265224344783910 ops=36913823 p=12 *)
Lemma bsim_5896_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_0LA1RE_---0RC_0LB1RA_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36913839). vm_cast_no_check (eq_refl (Some true)). Qed.
