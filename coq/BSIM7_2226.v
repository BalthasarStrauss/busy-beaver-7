(* BSIM7_2226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27029239919722 ops=31305376 p=12 *)
Lemma bsim_2226_00 : halts (TM_from_str "1RB1LC_1RC---_1LD1RF_1LE1LA_0LA0LG_0RC0RF_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31305392). vm_cast_no_check (eq_refl (Some true)). Qed.
