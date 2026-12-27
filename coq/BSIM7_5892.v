(* BSIM7_5892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31714881181445 ops=36865690 p=12 *)
Lemma bsim_5892_00 : halts (TM_from_str "1RB1LG_0LC0RE_1RD1LC_---1RE_1RF0RA_1RG0RC_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865706). vm_cast_no_check (eq_refl (Some true)). Qed.
