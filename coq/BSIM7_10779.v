(* BSIM7_10779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88833412167 ops=45245256 p=6 *)
Lemma bsim_10779_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LA1RF_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45245272). vm_cast_no_check (eq_refl (Some true)). Qed.
