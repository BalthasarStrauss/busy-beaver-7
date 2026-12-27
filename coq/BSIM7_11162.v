(* BSIM7_11162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=375017385491597 ops=44178152 p=12 *)
Lemma bsim_11162_00 : halts (TM_from_str "1RB1RA_1LC1RE_0LE0LD_1LA0LD_0RB0RF_1RA1RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44178168). vm_cast_no_check (eq_refl (Some true)). Qed.
