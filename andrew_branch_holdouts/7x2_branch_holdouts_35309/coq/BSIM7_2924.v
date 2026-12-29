(* BSIM7_2924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110692394 ops=26149832 p=12 *)
Lemma bsim_2924_00 : halts (TM_from_str "1RB1LA_0LA1LC_1RG0LD_0RE1LC_1RF---_1LE0RC_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26149848). vm_cast_no_check (eq_refl (Some true)). Qed.
