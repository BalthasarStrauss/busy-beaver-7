(* BSIM7_7315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74788030333 ops=32449298 p=12 *)
Lemma bsim_7315_00 : halts (TM_from_str "1RB1LA_1RC0RE_1RD0RG_0LA1LD_1RF1LE_---0RC_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32449314). vm_cast_no_check (eq_refl (Some true)). Qed.
