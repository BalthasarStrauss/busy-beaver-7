(* BSIM7_9427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107712432921604 ops=42372290 p=12 *)
Lemma bsim_9427_00 : halts (TM_from_str "1RB1LA_0RC0RF_0LD0RB_1LE1LE_0RA1LC_0LA1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42372306). vm_cast_no_check (eq_refl (Some true)). Qed.
