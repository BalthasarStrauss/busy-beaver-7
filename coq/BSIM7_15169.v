(* BSIM7_15169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18964963819 ops=26179560 p=8 *)
Lemma bsim_15169_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_1LA0RF_0LF0RG_1LC1LG_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26179576). vm_cast_no_check (eq_refl (Some true)). Qed.
