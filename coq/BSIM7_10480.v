(* BSIM7_10480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34180805173 ops=44700735 p=6 *)
Lemma bsim_10480_00 : halts (TM_from_str "1RB0LD_1RC0LA_1LB0RE_1RA1LE_1LF0RB_0RB0LG_---0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
