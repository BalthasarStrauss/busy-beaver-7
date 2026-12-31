(* BSIM7_18768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668318 ops=24826835 p=12 *)
Lemma bsim_18768_00 : halts (TM_from_str "1RB0RA_1RC0LG_1LD0LA_0LB1RE_---0RF_1RG0RA_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
