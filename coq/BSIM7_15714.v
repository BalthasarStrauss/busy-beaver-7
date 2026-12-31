(* BSIM7_15714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24658214951100 ops=27197112 p=12 *)
Lemma bsim_15714_00 : halts (TM_from_str "1RB0RA_0RC0LE_1RD0RE_1LB1RG_1RA1LF_1RB0LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27197128). vm_cast_no_check (eq_refl (Some true)). Qed.
