(* BSIM7_13551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92203537081522 ops=27530583 p=12 *)
Lemma bsim_13551_00 : halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_---1RB_1RF0RG_0LA0RE_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27530599). vm_cast_no_check (eq_refl (Some true)). Qed.
