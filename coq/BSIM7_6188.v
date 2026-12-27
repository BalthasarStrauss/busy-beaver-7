(* BSIM7_6188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176410200233862 ops=34814131 p=11 *)
Lemma bsim_6188_00 : halts (TM_from_str "1RB1RE_1RC0LA_1RD0LC_1RE0RE_1LF0RG_---1LC_1LA1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34814147). vm_cast_no_check (eq_refl (Some true)). Qed.
