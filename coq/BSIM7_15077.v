(* BSIM7_15077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195059443 ops=26166414 p=12 *)
Lemma bsim_15077_00 : halts (TM_from_str "1RB1RF_1RC0RF_1LD---_1RA1LE_0LA1LD_0RE0LG_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166430). vm_cast_no_check (eq_refl (Some true)). Qed.
