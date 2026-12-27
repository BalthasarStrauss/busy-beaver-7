(* BSIM7_4742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2003902706650 ops=35100507 p=12 *)
Lemma bsim_4742_00 : halts (TM_from_str "1RB1LG_1RC0RB_1RD0RE_1LE1LF_1RA0RD_0LD0LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35100523). vm_cast_no_check (eq_refl (Some true)). Qed.
