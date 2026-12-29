(* BSIM7_3179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36123683276 ops=26430241 p=12 *)
Lemma bsim_3179_00 : halts (TM_from_str "1RB1RE_0LC0RA_1LA1LD_1RE0LC_1LF1RD_---1LG_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26430257). vm_cast_no_check (eq_refl (Some true)). Qed.
