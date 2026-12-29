(* BSIM7_2818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118185324853664 ops=24186204 p=12 *)
Lemma bsim_2818_00 : halts (TM_from_str "1RB1LF_0LC1RA_---1LD_1LE0LG_1LA0RE_0LB1RE_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24186220). vm_cast_no_check (eq_refl (Some true)). Qed.
