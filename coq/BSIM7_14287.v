(* BSIM7_14287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668317 ops=24826835 p=12 *)
Lemma bsim_14287_00 : halts (TM_from_str "1RB0RA_1RC0LF_1RD0LA_0LE1LA_1RF0RE_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
