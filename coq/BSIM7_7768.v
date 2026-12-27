(* BSIM7_7768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70005003643 ops=30173622 p=12 *)
Lemma bsim_7768_00 : halts (TM_from_str "1RB0RE_0LC1RA_1RG1LD_1RB1LE_0LF1LE_1LC1LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30173638). vm_cast_no_check (eq_refl (Some true)). Qed.
