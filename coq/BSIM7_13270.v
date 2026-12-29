(* BSIM7_13270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186637240670804 ops=40548055 p=12 *)
Lemma bsim_13270_00 : halts (TM_from_str "1RB1RG_0LC1LF_1LF1RD_0RE1RA_1RC0RE_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40548071). vm_cast_no_check (eq_refl (Some true)). Qed.
