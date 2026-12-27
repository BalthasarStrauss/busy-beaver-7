(* BSIM7_10211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178256394357249 ops=43773276 p=12 *)
Lemma bsim_10211_00 : halts (TM_from_str "1RB1RA_1LC1RD_0RE0LD_0LC1RE_0LF1RG_1RF0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43773292). vm_cast_no_check (eq_refl (Some true)). Qed.
