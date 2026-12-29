(* BSIM7_14589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25629865453346 ops=22817447 p=12 *)
Lemma bsim_14589_00 : halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0RE0LG_0RA0LB_1RB0RF_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22817463). vm_cast_no_check (eq_refl (Some true)). Qed.
