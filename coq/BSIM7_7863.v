(* BSIM7_7863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35115628882846 ops=32743847 p=12 *)
Lemma bsim_7863_00 : halts (TM_from_str "1RB0LE_1RC1LG_1LC1LD_---0RA_1LF1RC_1LA1LE_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
