(* BSIM7_3133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47666963947961 ops=37686645 p=12 *)
Lemma bsim_3133_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LA1LD_0RD0LF_0RA---_0RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37686661). vm_cast_no_check (eq_refl (Some true)). Qed.
