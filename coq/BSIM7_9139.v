(* BSIM7_9139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17118128938048 ops=29720977 p=4 *)
Lemma bsim_9139_00 : halts (TM_from_str "1RB1LD_1RC1LD_0LD0RE_0LA1LB_0RD1LF_0RF0LG_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29720993). vm_cast_no_check (eq_refl (Some true)). Qed.
