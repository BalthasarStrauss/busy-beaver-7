(* BSIM7_3270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516772 ops=34342108 p=7 *)
Lemma bsim_3270_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RG_0RE0RA_1RB---_0RC1RE_1RB0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
