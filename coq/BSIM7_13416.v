(* BSIM7_13416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516772 ops=34342108 p=7 *)
Lemma bsim_13416_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RB1LD_0LE1RA_0RC0RA_0RD1RG_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
