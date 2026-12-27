(* BSIM7_11049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123283201742 ops=24882514 p=10 *)
Lemma bsim_11049_00 : halts (TM_from_str "1RB1LF_1LC0RE_1RC0LD_1LA1LG_1RA1LA_---0LC_1LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
