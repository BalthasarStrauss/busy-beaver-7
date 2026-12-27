(* BSIM7_5395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11852078108131 ops=26254626 p=12 *)
Lemma bsim_5395_00 : halts (TM_from_str "1RB0LG_1LC0RF_0RF0LD_1LE0LA_1LC---_1RA0RA_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26254642). vm_cast_no_check (eq_refl (Some true)). Qed.
