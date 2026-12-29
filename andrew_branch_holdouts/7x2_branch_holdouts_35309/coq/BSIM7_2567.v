(* BSIM7_2567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906574799526 ops=17657172 p=12 *)
Lemma bsim_2567_00 : halts (TM_from_str "1RB0RA_0RC0LE_0LD1LG_1LE1LC_0LF0RF_1RA1LD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17657188). vm_cast_no_check (eq_refl (Some true)). Qed.
