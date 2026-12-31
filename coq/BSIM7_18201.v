(* BSIM7_18201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49729815987009 ops=21940274 p=12 *)
Lemma bsim_18201_00 : halts (TM_from_str "1RB0RF_1RC0RC_0RD0RG_1RE1LA_1LF1RG_1RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21940290). vm_cast_no_check (eq_refl (Some true)). Qed.
