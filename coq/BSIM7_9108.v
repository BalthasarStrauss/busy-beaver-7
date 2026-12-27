(* BSIM7_9108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35445371521434 ops=25333067 p=12 *)
Lemma bsim_9108_00 : halts (TM_from_str "1RB1LD_1RC0LC_1RD1RF_1LE1LG_0LA1LE_1RA0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25333083). vm_cast_no_check (eq_refl (Some true)). Qed.
