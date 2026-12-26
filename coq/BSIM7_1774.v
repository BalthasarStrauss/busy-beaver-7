(* BSIM7_1774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17271816524652 ops=26084707 p=12 *)
Lemma bsim_1774_00 : halts (TM_from_str "1RB1RA_1RC0RA_1LD0RD_0RF0RE_---1LC_0LA0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26084723). vm_cast_no_check (eq_refl (Some true)). Qed.
