(* BSIM7_10012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429304296073 ops=43740786 p=12 *)
Lemma bsim_10012_00 : halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LA1LG_1RA1RC_1RA0LB_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
