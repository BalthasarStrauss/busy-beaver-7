(* BSIM7_465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3986761947175 ops=9593247 p=12 *)
Lemma bsim_465_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9593263). vm_cast_no_check (eq_refl (Some true)). Qed.
