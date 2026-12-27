(* BSIM7_10147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75212239662835 ops=32651235 p=10 *)
Lemma bsim_10147_00 : halts (TM_from_str "1RB0LF_0RC1RA_1RD0LG_0RE1RF_1RF---_0LG1RB_1LC1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32651251). vm_cast_no_check (eq_refl (Some true)). Qed.
