(* BSIM7_11919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134481588146031 ops=35243897 p=12 *)
Lemma bsim_11919_00 : halts (TM_from_str "1RB1LD_1LC1RF_1RD0LC_0LE0RE_1RB1LC_1LA0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243913). vm_cast_no_check (eq_refl (Some true)). Qed.
