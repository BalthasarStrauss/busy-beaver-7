(* BSIM7_18688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46603438872794 ops=24224092 p=7 *)
Lemma bsim_18688_00 : halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_0RA0LF_1RF---_1LG0RG_0LD0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24224108). vm_cast_no_check (eq_refl (Some true)). Qed.
