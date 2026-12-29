(* BSIM7_11947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131108569119 ops=22307804 p=12 *)
Lemma bsim_11947_00 : halts (TM_from_str "1RB1LD_1RC0LG_1LA0RF_0LA1RE_---0LA_1RB1RG_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307820). vm_cast_no_check (eq_refl (Some true)). Qed.
