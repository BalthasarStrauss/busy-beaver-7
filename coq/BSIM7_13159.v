(* BSIM7_13159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26925741888013 ops=25648016 p=12 *)
Lemma bsim_13159_00 : halts (TM_from_str "1RB0LD_1RC0RE_0RD---_1LA0LD_1RF1LG_1LA1RC_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25648032). vm_cast_no_check (eq_refl (Some true)). Qed.
