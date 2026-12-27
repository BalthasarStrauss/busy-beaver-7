(* BSIM7_9238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30277502506791 ops=41514163 p=8 *)
Lemma bsim_9238_00 : halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LA1RE_1RG0RF_0LA1RE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514179). vm_cast_no_check (eq_refl (Some true)). Qed.
