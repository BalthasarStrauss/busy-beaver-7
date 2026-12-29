(* BSIM7_7497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1111601259050 ops=359107071 p=4 *)
Lemma bsim_7497_00 : halts (TM_from_str "1RB1RD_1RC0RE_0LD1RE_1RG1LE_1LF0RC_0LC0LC_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 359107087). vm_cast_no_check (eq_refl (Some true)). Qed.
