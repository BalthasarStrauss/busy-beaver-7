(* BSIM7_5266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51199752216857 ops=29803042 p=9 *)
Lemma bsim_5266_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RA0RE_1RF0RC_0LA0RG_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29803058). vm_cast_no_check (eq_refl (Some true)). Qed.
