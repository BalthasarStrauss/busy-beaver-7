(* BSIM7_10415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130159839561014 ops=44479261 p=12 *)
Lemma bsim_10415_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD0RE_0LA0LD_0LF0RF_0RG---_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44479277). vm_cast_no_check (eq_refl (Some true)). Qed.
