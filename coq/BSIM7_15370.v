(* BSIM7_15370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61011045997 ops=26460639 p=12 *)
Lemma bsim_15370_00 : halts (TM_from_str "1RB0LC_0RC---_1RD1RG_0RE1LF_1LD1RE_1LD1LG_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26460655). vm_cast_no_check (eq_refl (Some true)). Qed.
