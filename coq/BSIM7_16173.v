(* BSIM7_16173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20018188304975 ops=20717306 p=12 *)
Lemma bsim_16173_00 : halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_1RE1RF_0RB1RE_---0LA_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717322). vm_cast_no_check (eq_refl (Some true)). Qed.
