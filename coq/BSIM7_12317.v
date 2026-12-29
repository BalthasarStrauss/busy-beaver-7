(* BSIM7_12317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43747931794057 ops=27440640 p=12 *)
Lemma bsim_12317_00 : halts (TM_from_str "1RB1RA_1RC1RE_0LD0RG_1LA1LE_0LC1LF_1RA0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27440656). vm_cast_no_check (eq_refl (Some true)). Qed.
