(* BSIM7_12166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91089469594 ops=31454877 p=12 *)
Lemma bsim_12166_00 : halts (TM_from_str "1RB1RF_1RC0LA_0LD0RD_0RE1LD_---1RB_1RA1LG_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31454893). vm_cast_no_check (eq_refl (Some true)). Qed.
