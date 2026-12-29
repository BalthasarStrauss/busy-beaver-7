(* BSIM7_2933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136521656 ops=26151919 p=12 *)
Lemma bsim_2933_00 : halts (TM_from_str "1RB---_1LC0LE_0LE1RD_1LG0RC_1LF1RA_0RA0LD_1LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
