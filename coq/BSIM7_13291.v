(* BSIM7_13291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50284770414462 ops=20383496 p=12 *)
Lemma bsim_13291_00 : halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LA1LC_0RA1RE_1RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383512). vm_cast_no_check (eq_refl (Some true)). Qed.
