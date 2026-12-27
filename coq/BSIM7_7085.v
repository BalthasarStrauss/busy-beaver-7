(* BSIM7_7085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368916146558 ops=20592804 p=10 *)
Lemma bsim_7085_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD0RD_1LA0LC_0RC0RF_1RG---_0RB0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20592820). vm_cast_no_check (eq_refl (Some true)). Qed.
