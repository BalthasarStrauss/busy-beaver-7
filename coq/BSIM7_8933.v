(* BSIM7_8933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74823057542312 ops=41101310 p=12 *)
Lemma bsim_8933_00 : halts (TM_from_str "1RB0LA_1RC1RF_0RD---_0RE1RA_1LA1LA_0LG1RA_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41101326). vm_cast_no_check (eq_refl (Some true)). Qed.
