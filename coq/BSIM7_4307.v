(* BSIM7_4307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18815409618 ops=24488859 p=9 *)
Lemma bsim_4307_00 : halts (TM_from_str "1RB0LE_1RC1RG_1LD1RF_0LE0LD_1LF1LA_1RA1LD_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24488875). vm_cast_no_check (eq_refl (Some true)). Qed.
