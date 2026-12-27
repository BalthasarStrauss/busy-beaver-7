(* BSIM7_10389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50829737375927 ops=44354959 p=6 *)
Lemma bsim_10389_00 : halts (TM_from_str "1RB0LE_0RC0LG_1LD1RE_1LA0RG_1LF0RF_0LB0LC_---1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44354975). vm_cast_no_check (eq_refl (Some true)). Qed.
