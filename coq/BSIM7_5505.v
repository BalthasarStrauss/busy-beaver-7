(* BSIM7_5505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66507104609677 ops=35252297 p=10 *)
Lemma bsim_5505_00 : halts (TM_from_str "1RB0LG_0LB1RC_0RD---_1RE0LA_1RF0RE_1LA1RB_1LA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35252313). vm_cast_no_check (eq_refl (Some true)). Qed.
